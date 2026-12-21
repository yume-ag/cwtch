import Cwytch.CBOR.Encoded
import Cwytch.CBOR.Float

/-!
# Decoding CBOR

Reads the binary encoding of RFC 8949 into `Encoded` items (ADR 0010): the
data item and how it was written. `decode` keeps only the data item
(`Encoded.forget`). Definite and indefinite lengths are both accepted, and
arguments written longer than needed. Each chunk of an indefinite-length
text string must be valid UTF-8 on its own (RFC 8949 §3.2.3).

The decoder works on a list of bytes, with plain recursion, so that it can
be reasoned about: `Cwytch.CBOR.RoundTrip` proves that it reads every
well-formed `Encoded` back from its bytes, and that what it reads is written
back as the bytes it was read from. Each function returns the item and the
rest of the input, or a failure with the rest of the input where it happened
(from which `decode` works out the offset).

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

/-- The width of an argument written after the initial byte, for additional
information `ai` from 24 to 27. -/
def argWidth : Nat → Option ArgWidth
  | 24 => some .w1
  | 25 => some .w2
  | 26 => some .w4
  | 27 => some .w8
  | _ => none

/-- The argument given by additional information `ai`, and its width, read
from `bs`, or `none` for an indefinite length. `start` is where the item
began. -/
def argument (start : List UInt8) (ai : Nat) (bs : List UInt8) :
    Except Failure (Option (ArgWidth × Nat) × List UInt8) :=
  if ai < 24 then .ok (some (.imm, ai), bs)
  else if ai = 31 then .ok (none, bs)
  else match argWidth ai with
    | none => fail start s!"additional information {ai} is reserved"
    | some w => match readBE w.bytes 0 bs with
      | some (n, rest) => .ok (some (w, n), rest)
      | none => fail [] "the input ends in the middle of an item"

/-- The first `n` bytes of `bs`. -/
def take (n : Nat) (bs : List UInt8) : Except Failure (List UInt8 × List UInt8) :=
  let c := bs.take n
  if c.length = n then .ok (c, bs.drop n)
  else fail bs s!"a string of {n} bytes runs past the end of the input"

/-- How the content of a string is read: as is for a byte string, as UTF-8
for a text string. -/
class Content (α : Type) where
  read : List UInt8 → Option α

instance : Content (List UInt8) := ⟨some⟩
instance : Content String := ⟨fun b => String.fromUTF8? ⟨b.toArray⟩⟩

/-- A definite-length string of `n` bytes whose length was written with
width `w`. `start` is where its head began. -/
def chunk {α : Type} [Content α] (start : List UInt8) (w : ArgWidth) (n : Nat) (bs : List UInt8) :
    Except Failure (Chunk α × List UInt8) := do
  let (b, bs) ← take n bs
  match Content.read b with
  | some a => .ok (⟨w, a⟩, bs)
  | none => fail start "a text string must be valid UTF-8"

/-- The chunks of an indefinite-length string of major type `mt`, up to the
break. -/
def chunks {α : Type} [Content α] (mt : Nat) : Nat → List UInt8 → Except Failure (List (Chunk α) × List UInt8)
  | 0, bs => fail bs "an indefinite-length string has no break"
  | _ + 1, [] => fail [] "an indefinite-length string has no break"
  | budget + 1, b :: bs =>
    if b = 0xff then .ok ([], bs)
    else if (b >>> 5).toNat ≠ mt then
      fail (b :: bs) "a chunk of an indefinite-length string must be a definite-length string of the same type"
    else do
      match ← argument (b :: bs) (b &&& 31).toNat bs with
      | (some (w, n), bs') =>
        let (c, bs') ← chunk (b :: bs) w n bs'
        let (cs, bs') ← chunks mt budget bs'
        .ok (c :: cs, bs')
      | (none, _) =>
        fail (b :: bs) "a chunk of an indefinite-length string must be a definite-length string of the same type"

/-- A simple value in the initial byte (below 20). -/
def simple0 (start : List UInt8) (ai : Nat) (bs : List UInt8) : Except Failure (Encoded × List UInt8) :=
  if ai < 20 then .ok (.simple ai, bs) else fail start s!"the additional information {ai} is reserved"

/-- A simple value in the byte after the initial byte (32 or more). -/
def simple1 (start : List UInt8) : List UInt8 → Except Failure (Encoded × List UInt8)
  | b :: rest =>
    if b.toNat < 32 then fail start "a simple value below 32 must be in the initial byte"
    else .ok (.simple b.toNat, rest)
  | [] => fail [] "the input ends in the middle of an item"

/-- A float of width `w`. -/
def float (w : FloatWidth) (bs : List UInt8) : Except Failure (Encoded × List UInt8) :=
  match readBE w.bytes 0 bs with
  | some (n, rest) => .ok (.float w n, rest)
  | none => fail [] "the input ends in the middle of an item"

/-- An item of major type 7: a simple value or a float. A simple value below 32
in two bytes is not well-formed (RFC 8949 §3.3). -/
def simple (start : List UInt8) (ai : Nat) (bs : List UInt8) : Except Failure (Encoded × List UInt8) :=
  match ai with
  | 20 => .ok (.bool false, bs)
  | 21 => .ok (.bool true, bs)
  | 22 => .ok (.null, bs)
  | 23 => .ok (.undefined, bs)
  | 25 => float .half bs
  | 26 => float .single bs
  | 27 => float .double bs
  | 24 => simple1 start bs
  | 31 => fail start "a break with no indefinite-length item to end"
  | _ => simple0 start ai bs

mutual
/-- One data item, nested at most `depth` deep. -/
def item (budget : Nat) : Nat → List UInt8 → Except Failure (Encoded × List UInt8)
  | 0, bs => fail bs "items are nested too deeply"
  | _ + 1, [] => fail [] "the input ends in the middle of an item"
  | depth + 1, ib :: bs =>
    let mt := (ib >>> 5).toNat
    let ai := (ib &&& 31).toNat
    if mt = 7 then simple (ib :: bs) ai bs
    else do
      let (arg, bs') ← argument (ib :: bs) ai bs
      match mt, arg with
      | 0, some (w, n) => .ok (.uint w n, bs')
      | 1, some (w, n) => .ok (.nint w n, bs')
      | 2, some (w, n) => do
        let (c, bs') ← chunk (ib :: bs) w n bs'
        .ok (.bytes (.definite c), bs')
      | 2, none => do
        let (cs, bs') ← chunks 2 budget bs'
        .ok (.bytes (.indefinite cs), bs')
      | 3, some (w, n) => do
        let (c, bs') ← chunk (ib :: bs) w n bs'
        .ok (.text (.definite c), bs')
      | 3, none => do
        let (cs, bs') ← chunks 3 budget bs'
        .ok (.text (.indefinite cs), bs')
      | 4, some (w, n) => do
        let (xs, bs') ← items budget depth n bs'
        .ok (.array (.definite w) xs, bs')
      | 4, none => do
        let (xs, bs') ← itemsUntilBreak budget depth budget bs'
        .ok (.array .indefinite xs, bs')
      | 5, some (w, n) => do
        let (kvs, bs') ← pairs budget depth n bs'
        .ok (.map (.definite w) kvs, bs')
      | 5, none => do
        let (kvs, bs') ← pairsUntilBreak budget depth budget bs'
        .ok (.map .indefinite kvs, bs')
      | 6, some (w, n) => do
        let (v, bs') ← item budget depth bs'
        .ok (.tag w n v, bs')
      | _, none => fail (ib :: bs) s!"major type {mt} can't have an indefinite length"
      -- Major type 7 was handled above, and there is no other.
      | _, some _ => fail (ib :: bs) s!"major type {mt} doesn't exist"
  termination_by depth => (depth, 0)

/-- `n` data items. -/
def items (budget depth : Nat) : Nat → List UInt8 → Except Failure (List Encoded × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, bs) ← item budget depth bs
    let (xs, bs) ← items budget depth n bs
    .ok (x :: xs, bs)
  termination_by n => (depth, n + 1)

/-- `n` pairs of data items. -/
def pairs (budget depth : Nat) : Nat → List UInt8 → Except Failure (List (Encoded × Encoded) × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (k, bs) ← item budget depth bs
    let (v, bs) ← item budget depth bs
    let (kvs, bs) ← pairs budget depth n bs
    .ok ((k, v) :: kvs, bs)
  termination_by n => (depth, n + 1)

/-- Data items up to a break. -/
def itemsUntilBreak (budget depth : Nat) : Nat → List UInt8 → Except Failure (List Encoded × List UInt8)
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
def pairsUntilBreak (budget depth : Nat) : Nat → List UInt8 → Except Failure (List (Encoded × Encoded) × List UInt8)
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

/-- Decode exactly one data item from `bs`, with how it was written. -/
def decodeEncodedList (bs : List UInt8) : Except DecodeError Encoded :=
  match Decode.item bs.length maxDepth bs with
  | .ok (v, []) => .ok v
  | .ok (_, rest) => .error { pos := bs.length - rest.length, msg := "there are bytes after the data item" }
  | .error f => .error { pos := bs.length - f.rest.length, msg := f.msg }

/-- Decode exactly one data item from `b`, with how it was written. -/
def decodeEncoded (b : ByteArray) : Except DecodeError Encoded := decodeEncodedList b.data.toList

/-- Decode exactly one data item from `bs`. -/
def decodeList (bs : List UInt8) : Except DecodeError CBOR := Encoded.forget <$> decodeEncodedList bs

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

/-- The encoding indicator for an argument `n` written with width `w` (RFC
8949 §8.1): none for the shortest form, else `_0` to `_3` for 1 to 8 bytes
after the initial byte. -/
def ArgWidth.indicator (w : ArgWidth) (n : Nat) : String :=
  if w == ArgWidth.shortest n then ""
  else match w with
    | .imm => ""
    | .w1 => "_0"
    | .w2 => "_1"
    | .w4 => "_2"
    | .w8 => "_3"

/-- A string in diagnostic notation: a definite one with its length's
indicator; an indefinite one as `(_ chunk, ...)`, or `''_` / `""_` with no
chunks. -/
def Str.toDiag {α : Type} (show_ : α → String) (size : α → Nat) (empty : String) : Str α → String
  | .definite c => show_ c.val ++ c.w.indicator (size c.val)
  | .indefinite [] => empty ++ "_"
  | .indefinite cs =>
    "(_ " ++ ", ".intercalate (cs.map fun c => show_ c.val ++ c.w.indicator (size c.val)) ++ ")"

/-- The opening of an array or map of `n` entries: `_` for an indefinite
length, the indicator of a definite one. -/
def Length.indicator (n : Nat) : Length → String
  | .definite w => w.indicator n
  | .indefinite => "_"

/-- An encoded item in diagnostic notation, with the encoding indicators of
RFC 8949 §8.1 (RFC 8610 Appendix G) where it isn't written the preferred way:
`_` for an indefinite length (`[_ 1, 2]`, `(_ "a", "b")`), and `_0` to `_3` for
an argument written in 1 to 8 bytes after the initial byte (`1_0`, `[_1 1]`,
`24_0(h'00')`). Floats always show their width, as `toDiag` writes them. -/
partial def Encoded.toDiag : Encoded → String
  | .uint w n => s!"{n}{w.indicator n}"
  | .nint w n => s!"-{n + 1}{w.indicator n}"
  | .bytes s => s.toDiag (fun b => CBOR.toDiag (.bytes b)) List.length "''"
  | .text s => s.toDiag (fun t => CBOR.toDiag (.text t)) String.utf8ByteSize "\"\""
  | .array len xs =>
    let ind := len.indicator xs.length
    "[" ++ ind ++ (if ind.isEmpty || xs.isEmpty then "" else " ") ++
      ", ".intercalate (xs.map Encoded.toDiag) ++ (if ind == "_" && xs.isEmpty then " " else "") ++ "]"
  | .map len kvs =>
    let ind := len.indicator kvs.length
    "{" ++ ind ++ (if ind.isEmpty || kvs.isEmpty then "" else " ") ++
      ", ".intercalate (kvs.map fun (k, v) => Encoded.toDiag k ++ ": " ++ Encoded.toDiag v) ++
      (if ind == "_" && kvs.isEmpty then " " else "") ++ "}"
  | .tag w t v => s!"{t}{w.indicator t}({Encoded.toDiag v})"
  | e => CBOR.toDiag e.forget

end Cwytch.CBOR
