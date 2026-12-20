import Cwytch.CBOR
import Cwytch.CBOR.Float

/-!
# Decoding CBOR

Reads the binary encoding of RFC 8949 into the data items of `Cwytch.CBOR`.
Definite and indefinite lengths are both accepted. Floats and simple values
other than `false`, `true`, `null` and `undefined` are rejected, since the
data model doesn't have them yet.

The decoder works on a list of bytes, with plain recursion, so that it can
be reasoned about: `Cwytch.CBOR.RoundTrip` proves that it reads back what
`Cwytch.CBOR.Encode` writes. Each function returns the item and the rest of
the input, or a failure with the rest of the input where it happened (from
which `decode` works out the offset).

Recursion is bounded by `depth`, the nesting allowed, and the loops over
indefinite-length items by `budget`, which `decode` sets to the input's
length: each item takes at least one byte.
-/

namespace Cwytch.CBOR

structure DecodeError where
  /-- The offset in the input. -/
  pos : Nat
  msg : String
  deriving Repr

instance : ToString DecodeError := ⟨fun e => s!"byte {e.pos}: {e.msg}"⟩

namespace Decode

/-- Why decoding failed, and the rest of the input where it did. -/
structure Failure where
  rest : List UInt8
  msg : String

def fail {α : Type} (rest : List UInt8) (msg : String) : Except Failure α := .error ⟨rest, msg⟩

/-- `k` bytes, most significant first, after `acc`. -/
def readBE : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | _ + 1, _, [] => none
  | k + 1, acc, b :: bs => readBE k (acc * 256 + b.toNat) bs

/-- The number of bytes after the initial byte that hold the argument, for
additional information `ai` from 24 to 27. -/
def argWidth : Nat → Option Nat
  | 24 => some 1
  | 25 => some 2
  | 26 => some 4
  | 27 => some 8
  | _ => none

/-- The argument given by additional information `ai`, read from `bs`, or
`none` for an indefinite length. `start` is where the item began. -/
def argument (start : List UInt8) (ai : Nat) (bs : List UInt8) : Except Failure (Option Nat × List UInt8) :=
  if ai < 24 then .ok (some ai, bs)
  else if ai = 31 then .ok (none, bs)
  else match argWidth ai with
    | none => fail start s!"additional information {ai} is reserved"
    | some k => match readBE k 0 bs with
      | some (n, rest) => .ok (some n, rest)
      | none => fail [] "the input ends in the middle of an item"

/-- The first `n` bytes of `bs`. -/
def take (n : Nat) (bs : List UInt8) : Except Failure (List UInt8 × List UInt8) :=
  let c := bs.take n
  if c.length = n then .ok (c, bs.drop n)
  else fail bs s!"a string of {n} bytes runs past the end of the input"

/-- The chunks of an indefinite-length string of major type `mt`, up to the
break, after the chunks `acc` (kept in reverse, and joined at the end). -/
def chunks (mt : Nat) : Nat → List (List UInt8) → List UInt8 → Except Failure (List UInt8 × List UInt8)
  | 0, _, bs => fail bs "an indefinite-length string has no break"
  | _ + 1, _, [] => fail [] "an indefinite-length string has no break"
  | budget + 1, acc, b :: bs =>
    if b = 0xff then .ok (acc.reverse.flatten, bs)
    else if (b >>> 5).toNat ≠ mt || (b &&& 31) = 31 then
      fail (b :: bs) "a chunk of an indefinite-length string must be a definite-length string of the same type"
    else do
      let (n, bs) ← argument (b :: bs) (b &&& 31).toNat bs
      let (c, bs) ← take (n.getD 0) bs
      chunks mt budget (c :: acc) bs

/-- A simple value in the initial byte (below 20). -/
def simple0 (start : List UInt8) (ai : Nat) (bs : List UInt8) : Except Failure (CBOR × List UInt8) :=
  if ai < 20 then .ok (.simple ai, bs) else fail start s!"the additional information {ai} is reserved"

/-- A simple value in the byte after the initial byte (32 or more). -/
def simple1 (start : List UInt8) : List UInt8 → Except Failure (CBOR × List UInt8)
  | b :: rest =>
    if b.toNat < 32 then fail start "a simple value below 32 must be in the initial byte"
    else .ok (.simple b.toNat, rest)
  | [] => fail [] "the input ends in the middle of an item"

/-- An item of major type 7: a simple value or a float. A simple value below 32
in two bytes is not well-formed (RFC 8949 §3.3). -/
def simple (start : List UInt8) (ai : Nat) (bs : List UInt8) : Except Failure (CBOR × List UInt8) :=
  let float (w : FloatWidth) : Except Failure (CBOR × List UInt8) :=
    match readBE w.bytes 0 bs with
    | some (n, rest) => .ok (.float w n, rest)
    | none => fail [] "the input ends in the middle of an item"
  match ai with
  | 20 => .ok (.bool false, bs)
  | 21 => .ok (.bool true, bs)
  | 22 => .ok (.null, bs)
  | 23 => .ok (.undefined, bs)
  | 25 => float .half
  | 26 => float .single
  | 27 => float .double
  | 24 => simple1 start bs
  | 31 => fail start "a break with no indefinite-length item to end"
  | _ => simple0 start ai bs

def text (start : List UInt8) (b : List UInt8) (bs : List UInt8) : Except Failure (CBOR × List UInt8) :=
  match String.fromUTF8? ⟨b.toArray⟩ with
  | some s => .ok (.text s, bs)
  | none => fail start "a text string must be valid UTF-8"

mutual
/-- One data item, nested at most `depth` deep. -/
def item (budget : Nat) : Nat → List UInt8 → Except Failure (CBOR × List UInt8)
  | 0, bs => fail bs "items are nested too deeply"
  | _ + 1, [] => fail [] "the input ends in the middle of an item"
  | depth + 1, ib :: bs =>
    let mt := (ib >>> 5).toNat
    let ai := (ib &&& 31).toNat
    if mt = 7 then simple (ib :: bs) ai bs
    else do
      let (arg, bs) ← argument (ib :: bs) ai bs
      match mt, arg with
      | 0, some n => .ok (.uint n, bs)
      | 1, some n => .ok (.nint n, bs)
      | 2, some n => do
        let (b, bs) ← take n bs
        .ok (.bytes b, bs)
      | 2, none => do
        let (b, bs) ← chunks 2 budget [] bs
        .ok (.bytes b, bs)
      | 3, some n => do
        let (b, bs) ← take n bs
        text (ib :: bs) b bs
      | 3, none => do
        let (b, bs) ← chunks 3 budget [] bs
        text (ib :: bs) b bs
      | 4, some n => do
        let (xs, bs) ← items budget depth n bs
        .ok (.array xs, bs)
      | 4, none => do
        let (xs, bs) ← itemsUntilBreak budget depth budget bs
        .ok (.array xs, bs)
      | 5, some n => do
        let (kvs, bs) ← pairs budget depth n bs
        .ok (.map kvs, bs)
      | 5, none => do
        let (kvs, bs) ← pairsUntilBreak budget depth budget bs
        .ok (.map kvs, bs)
      | _, some n => do
        let (v, bs) ← item budget depth bs
        .ok (.tag n v, bs)
      | _, none => fail (ib :: bs) s!"major type {mt} can't have an indefinite length"
  termination_by depth => (depth, 0)

/-- `n` data items. -/
def items (budget depth : Nat) : Nat → List UInt8 → Except Failure (List CBOR × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, bs) ← item budget depth bs
    let (xs, bs) ← items budget depth n bs
    .ok (x :: xs, bs)
  termination_by n => (depth, n + 1)

/-- `n` pairs of data items. -/
def pairs (budget depth : Nat) : Nat → List UInt8 → Except Failure (List (CBOR × CBOR) × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (k, bs) ← item budget depth bs
    let (v, bs) ← item budget depth bs
    let (kvs, bs) ← pairs budget depth n bs
    .ok ((k, v) :: kvs, bs)
  termination_by n => (depth, n + 1)

/-- Data items up to a break. -/
def itemsUntilBreak (budget depth : Nat) : Nat → List UInt8 → Except Failure (List CBOR × List UInt8)
  | 0, bs => fail bs "an indefinite-length array has no break"
  | _ + 1, [] => fail [] "an indefinite-length array has no break"
  | k + 1, b :: bs =>
    if b = 0xff then .ok ([], bs)
    else do
      let (x, bs) ← item budget depth (b :: bs)
      let (xs, bs) ← itemsUntilBreak budget depth k bs
      .ok (x :: xs, bs)
  termination_by k => (depth, k + 1)

/-- Pairs of data items up to a break. -/
def pairsUntilBreak (budget depth : Nat) : Nat → List UInt8 → Except Failure (List (CBOR × CBOR) × List UInt8)
  | 0, bs => fail bs "an indefinite-length map has no break"
  | _ + 1, [] => fail [] "an indefinite-length map has no break"
  | k + 1, b :: bs =>
    if b = 0xff then .ok ([], bs)
    else do
      let (key, bs) ← item budget depth (b :: bs)
      let (v, bs) ← item budget depth bs
      let (kvs, bs) ← pairsUntilBreak budget depth k bs
      .ok ((key, v) :: kvs, bs)
  termination_by k => (depth, k + 1)
end

end Decode

/-- How deeply items may nest. -/
def maxDepth : Nat := 1000

/-- Decode exactly one data item from `bs`. -/
def decodeList (bs : List UInt8) : Except DecodeError CBOR :=
  match Decode.item bs.length maxDepth bs with
  | .ok (v, []) => .ok v
  | .ok (_, rest) => .error { pos := bs.length - rest.length, msg := "there are bytes after the data item" }
  | .error f => .error { pos := bs.length - f.rest.length, msg := f.msg }

/-- Decode exactly one data item from `b`. -/
def decode (b : ByteArray) : Except DecodeError CBOR := decodeList b.data.toList

/-- The content of a byte string under `.cbor` (one data item) or `.cborseq`
(a sequence of items, taken as an array). As RFC 8610 §3.8.4 suggests, a
sequence is read by wrapping it as an indefinite-length array. -/
def decodeContent (seq : Bool) (b : List UInt8) : Option CBOR :=
  (decodeList (if seq then 0x9f :: (b ++ [0xff]) else b)).toOption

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
  | .float w bits => CBOR.floatDiag w bits
  | .bool b => toString b
  | .null => "null"
  | .undefined => "undefined"
  | .simple n => s!"simple({n})"

end Cwytch.CBOR
