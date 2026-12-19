import Cwytch.CBOR

/-!
# Decoding CBOR

Reads the binary encoding of RFC 8949 into the data items of `Cwytch.CBOR`.
Definite and indefinite lengths are both accepted. Floats and simple values
other than `false`, `true`, `null` and `undefined` are rejected, since the
data model doesn't have them yet.

This decoder isn't verified: there is no encoder yet to prove a round trip
against.
-/

namespace Cwytch.CBOR

structure DecodeError where
  /-- The offset in the input. -/
  pos : Nat
  msg : String
  deriving Repr

instance : ToString DecodeError := ⟨fun e => s!"byte {e.pos}: {e.msg}"⟩

abbrev D := StateT Nat (ReaderT ByteArray (Except DecodeError))

namespace Decode

def fail {α : Type} (msg : String) : D α := do throw { pos := (← get), msg }

def failAt {α : Type} (pos : Nat) (msg : String) : D α := throw { pos, msg }

def remaining : D Nat := return (← read).size - (← get)

def byte : D UInt8 := do
  let pos ← get
  let some b := (← read)[pos]? | fail "the input ends in the middle of an item"
  set (pos + 1)
  return b

def peekByte : D (Option UInt8) := return (← read)[← get]?

/-- `n` bytes, big-endian. -/
def bigEndian (n : Nat) : D Nat := do
  let mut v := 0
  for _ in [0:n] do v := v * 256 + (← byte).toNat
  return v

/-- The argument of an item, from its additional information; `none` for
an indefinite length. -/
def argument (ai : Nat) : D (Option Nat) := do
  if ai < 24 then return some ai
  match ai with
  | 24 => return some (← bigEndian 1)
  | 25 => return some (← bigEndian 2)
  | 26 => return some (← bigEndian 4)
  | 27 => return some (← bigEndian 8)
  | 31 => return none
  | _ => fail s!"additional information {ai} is reserved"

def take (n : Nat) : D ByteArray := do
  unless n ≤ (← remaining) do fail s!"a string of {n} bytes runs past the end of the input"
  let pos ← get
  set (pos + n)
  return (← read).extract pos (pos + n)

/-- Is the next byte the "break" that ends an indefinite-length item? -/
def atBreak : D Bool := do
  if (← peekByte) == some 0xff then
    discard byte
    return true
  return false

/-- The bytes of a byte or text string of major type `mt`. An
indefinite-length string is a sequence of definite-length chunks. -/
def stringBytes (mt : Nat) (arg : Option Nat) : D ByteArray := do
  match arg with
  | some n => take n
  | none =>
    let mut out := ByteArray.empty
    -- Each chunk takes at least one byte, so this many steps are enough.
    for _ in [0:(← remaining) + 1] do
      if ← atBreak then return out
      let ib ← byte
      unless (ib >>> 5).toNat == mt && (ib &&& 31) != 31 do
        fail "a chunk of an indefinite-length string must be a definite-length string of the same type"
      let some n ← argument (ib &&& 31).toNat | fail "unreachable"
      out := out ++ (← take n)
    fail "an indefinite-length string has no break"

def item : Nat → D CBOR
  | 0 => fail "items are nested too deeply"
  | depth + 1 => do
    let start ← get
    let ib ← byte
    let mt := (ib >>> 5).toNat
    let ai := (ib &&& 31).toNat
    if mt == 7 then
      match ai with
      | 20 => return .bool false
      | 21 => return .bool true
      | 22 => return .null
      | 23 => return .undefined
      | 25 | 26 | 27 => failAt start "floats aren't supported yet"
      | 31 => failAt start "a break with no indefinite-length item to end"
      | _ => failAt start s!"simple values other than false, true, null and undefined aren't supported yet"
    let arg ← argument ai
    let need : D Nat := match arg with
      | some n => pure n
      | none => fail s!"major type {mt} can't have an indefinite length"
    match mt with
    | 0 => return .uint (← need)
    | 1 => return .nint (← need)
    | 2 => return .bytes (← stringBytes 2 arg).toList
    | 3 =>
      match String.fromUTF8? (← stringBytes 3 arg) with
      | some s => return .text s
      | none => fail "a text string must be valid UTF-8"
    | 4 =>
      let mut xs := #[]
      match arg with
      | some n =>
        unless n ≤ (← remaining) do fail s!"an array of {n} items runs past the end of the input"
        for _ in [0:n] do xs := xs.push (← item depth)
        return .array xs.toList
      | none =>
        for _ in [0:(← remaining) + 1] do
          if ← atBreak then return .array xs.toList
          xs := xs.push (← item depth)
        fail "an indefinite-length array has no break"
    | 5 =>
      let mut kvs := #[]
      match arg with
      | some n =>
        unless 2 * n ≤ (← remaining) do fail s!"a map of {n} entries runs past the end of the input"
        for _ in [0:n] do
          let k ← item depth
          kvs := kvs.push (k, ← item depth)
        return .map kvs.toList
      | none =>
        for _ in [0:(← remaining) + 1] do
          if ← atBreak then return .map kvs.toList
          let k ← item depth
          kvs := kvs.push (k, ← item depth)
        fail "an indefinite-length map has no break"
    | _ => return .tag (← need) (← item depth)

end Decode

/-- How deeply items may nest. -/
def maxDepth : Nat := 1000

/-- Decode exactly one data item from `b`. -/
def decode (b : ByteArray) : Except DecodeError CBOR :=
  match ((do
      let v ← Decode.item maxDepth
      unless (← Decode.remaining) == 0 do Decode.fail "there are bytes after the data item"
      return v : D CBOR).run 0).run b with
  | .ok (v, _) => .ok v
  | .error e => .error e

/-! ## Diagnostic notation -/

def hexByte (b : UInt8) : String :=
  let d (n : Nat) := "0123456789abcdef".toList[n]!
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- A data item in the diagnostic notation of RFC 8949 §8, for messages. -/
partial def toDiag : CBOR → String
  | .uint n => toString n
  | .nint n => s!"-{n + 1}"
  | .bytes b => "h'" ++ String.join (b.map hexByte) ++ "'"
  | .text s => s.quote
  | .array xs => "[" ++ ", ".intercalate (xs.map toDiag) ++ "]"
  | .map kvs => "{" ++ ", ".intercalate (kvs.map fun (k, v) => toDiag k ++ ": " ++ toDiag v) ++ "}"
  | .tag t v => s!"{t}({toDiag v})"
  | .bool b => toString b
  | .null => "null"
  | .undefined => "undefined"

end Cwytch.CBOR
