import Cwtch.CBOR.Encoded

/-!
# Decoding CBOR: the definition

Reads the binary encoding of RFC 8949 into `Encoded` items (ADR 0010): the
data item and how it was written. `decode` keeps only the data item
(`Encoded.forget`, in Cwtch.CBOR.Decode). Definite and indefinite lengths are both accepted, and
arguments written longer than needed. Each chunk of an indefinite-length
text string must be valid UTF-8 on its own (RFC 8949 §3.2.3).

The decoder works on a list of bytes, with plain recursion, so that it can
be reasoned about: `Cwtch.CBOR.RoundTrip` proves that it reads every
well-formed `Encoded` back from its bytes, and that what it reads is written
back as the bytes it was read from. Each function returns the item and the
rest of the input, or a failure with the rest of the input where it happened
(from which `decodeEncodedList` works out the offset).

Compiled code runs `decodeEncodedBytes` (Cwtch.CBOR.DecodeBytes) instead,
proved equal to `decodeEncodedList` (ADR 0003).

The functions over items recurse structurally on `fuel`, which every call
lowers by one, so the kernel can unfold them, and `decide +kernel` can run a
validation that decodes embedded CBOR (`.cbor`). `decodeEncodedList` gives
twice the input's length and one more (`decodeFuel`): every well-formed
encoding is read within that (`Cwtch.CBOR.RoundTrip`), so running out can
only change the message for input that isn't well-formed. Nesting is limited
by `depth`, and the loop over the chunks of an indefinite-length string by
`budget`, the input's length: each chunk takes at least one byte.
-/

namespace Cwtch.CBOR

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

/-- A string of major type `mt` with argument `arg`: its content, or with an
indefinite length its chunks. `start` is where its head began. -/
def str {α : Type} [Content α] (mt budget : Nat) (start : List UInt8) :
    Option (ArgWidth × Nat) → List UInt8 → Except Failure (Str α × List UInt8)
  | some (w, n), bs => do
    let (c, bs) ← chunk start w n bs
    .ok (.definite c, bs)
  | none, bs => do
    let (cs, bs) ← chunks mt budget bs
    .ok (.indefinite cs, bs)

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

/-- Why decoding stopped when the fuel ran out. `decodeEncodedList` gives
enough fuel for every well-formed encoding. -/
def outOfFuel : String := "the input is too large to decode"

/-- Why an indefinite-length map ends with a key and no value. -/
def noValue : String := "the last key of an indefinite-length map has no value"

mutual
/-- One data item, nested at most `depth` deep, in at most `fuel` steps. -/
def item (budget : Nat) : Nat → Nat → List UInt8 → Except Failure (Encoded × List UInt8)
  | 0, _, bs => fail bs outOfFuel
  | _ + 1, 0, bs => fail bs "items are nested too deeply"
  | _ + 1, _ + 1, [] => fail [] "the input ends in the middle of an item"
  | fuel + 1, depth + 1, ib :: bs =>
    let mt := (ib >>> 5).toNat
    let ai := (ib &&& 31).toNat
    if mt = 7 then simple (ib :: bs) ai bs
    else do
      let (arg, bs') ← argument (ib :: bs) ai bs
      match mt, arg with
      | 0, some (w, n) => .ok (.uint w n, bs')
      | 1, some (w, n) => .ok (.nint w n, bs')
      | 2, arg => do
        let (s, bs') ← str 2 budget (ib :: bs) arg bs'
        .ok (.bytes s, bs')
      | 3, arg => do
        let (s, bs') ← str 3 budget (ib :: bs) arg bs'
        .ok (.text s, bs')
      | 4, some (w, n) => do
        let (xs, bs') ← items budget fuel depth n bs'
        .ok (.array (.definite w) xs, bs')
      | 4, none => do
        let (xs, bs') ← itemsUntilBreak budget fuel depth bs'
        .ok (.array .indefinite xs, bs')
      | 5, some (w, n) => do
        let (kvs, bs') ← pairs budget fuel depth n bs'
        .ok (.map (.definite w) kvs, bs')
      | 5, none => do
        let (kvs, bs') ← pairsUntilBreak budget fuel depth bs'
        .ok (.map .indefinite kvs, bs')
      | 6, some (w, n) => do
        let (v, bs') ← item budget fuel depth bs'
        .ok (.tag w n v, bs')
      | _, none => fail (ib :: bs) s!"major type {mt} can't have an indefinite length"
      -- Major type 7 was handled above, and there is no other.
      | _, some _ => fail (ib :: bs) s!"major type {mt} doesn't exist"

/-- `n` data items. -/
def items (budget : Nat) : Nat → Nat → Nat → List UInt8 → Except Failure (List Encoded × List UInt8)
  | _, _, 0, bs => .ok ([], bs)
  | 0, _, _ + 1, bs => fail bs outOfFuel
  | fuel + 1, depth, n + 1, bs => do
    let (x, bs) ← item budget fuel depth bs
    let (xs, bs) ← items budget fuel depth n bs
    .ok (x :: xs, bs)

/-- `n` pairs of data items. -/
def pairs (budget : Nat) : Nat → Nat → Nat → List UInt8 → Except Failure (List (Encoded × Encoded) × List UInt8)
  | _, _, 0, bs => .ok ([], bs)
  | 0, _, _ + 1, bs => fail bs outOfFuel
  | fuel + 1, depth, n + 1, bs => do
    let (k, bs) ← item budget fuel depth bs
    let (v, bs) ← item budget fuel depth bs
    let (kvs, bs) ← pairs budget fuel depth n bs
    .ok ((k, v) :: kvs, bs)

/-- Data items up to a break. -/
def itemsUntilBreak (budget : Nat) : Nat → Nat → List UInt8 → Except Failure (List Encoded × List UInt8)
  | 0, _, bs => fail bs outOfFuel
  | _ + 1, _, [] => fail [] "an indefinite-length array has no break"
  | fuel + 1, depth, b :: bs =>
    if b = 0xff then .ok ([], bs)
    else do
      let (x, bs) ← item budget fuel depth (b :: bs)
      let (xs, bs) ← itemsUntilBreak budget fuel depth bs
      .ok (x :: xs, bs)

/-- Pairs of data items up to a break. -/
def pairsUntilBreak (budget : Nat) : Nat → Nat → List UInt8 → Except Failure (List (Encoded × Encoded) × List UInt8)
  | 0, _, bs => fail bs outOfFuel
  | _ + 1, _, [] => fail [] "an indefinite-length map has no break"
  | fuel + 1, depth, b :: bs =>
    if b = 0xff then .ok ([], bs)
    else do
      let (key, bs) ← item budget fuel depth (b :: bs)
      -- A break here ends the map after a key with no value.
      if bs.head? = some 0xff then fail bs noValue
      else do
        let (v, bs) ← item budget fuel depth bs
        let (kvs, bs) ← pairsUntilBreak budget fuel depth bs
        .ok ((key, v) :: kvs, bs)
end

end Decode

/-- How deeply items may nest. -/
def maxDepth : Nat := 1000

/-- The fuel for an input of `n` bytes. Each step of the decoder reads at
least one byte, except the step that ends a list of items, so twice the
bytes and one more is enough. `Cwtch.CBOR.RoundTrip` uses this bound to show
that every well-formed encoding is read back. -/
def decodeFuel (n : Nat) : Nat := 2 * n + 1

/-- Decode exactly one data item from `bs`, with how it was written. -/
def decodeEncodedList (bs : List UInt8) : Except DecodeError Encoded :=
  match Decode.item bs.length (decodeFuel bs.length) maxDepth bs with
  | .ok (v, []) => .ok v
  | .ok (_, rest) => .error { pos := bs.length - rest.length, msg := "there are bytes after the data item" }
  | .error f => .error { pos := bs.length - f.rest.length, msg := f.msg }

end Cwtch.CBOR
