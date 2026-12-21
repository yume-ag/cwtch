import Cwytch.CBOR.Encode

/-!
# Encoded data items

A data item together with every choice made in writing it (ADR 0010): how
each argument is written, whether arrays, maps and strings have definite or
indefinite lengths, how an indefinite-length string is split into chunks,
and the order of map entries. `forget` gives the data item, `serialize` the
bytes.

The well-formed encodings of a data item are the `Encoded` values that
`forget` maps to it and whose arguments fit their widths (`wellFormed`).
`preferred` is the one `Cwytch.CBOR.Encode` writes:
`serialize (preferred v) = encode v`.

Simple values have no choice: below 24 they are in the initial byte, from 32
in the byte after it, and anything else is not well-formed (RFC 8949 §3.3).
Neither do floats, whose width is part of the data item (ADR 0005).
-/

namespace Cwytch.CBOR

/-- How an argument (an integer, a length or a tag number) is written: in
the initial byte, or in 1, 2, 4 or 8 bytes after it. -/
inductive ArgWidth where
  | imm
  | w1
  | w2
  | w4
  | w8
  deriving Repr, DecidableEq, Inhabited

namespace ArgWidth

/-- The bytes after the initial byte. -/
def bytes : ArgWidth → Nat
  | imm => 0
  | w1 => 1
  | w2 => 2
  | w4 => 4
  | w8 => 8

/-- Whether the argument `n` can be written with this width. -/
def fits : ArgWidth → Nat → Bool
  | imm, n => n < 24
  | w, n => n < 2 ^ (8 * w.bytes)

/-- The additional information of the initial byte, for argument `n`. -/
def ai : ArgWidth → Nat → Nat
  | imm, n => n
  | w1, _ => 24
  | w2, _ => 25
  | w4, _ => 26
  | w8, _ => 27

/-- The shortest width for `n`, as preferred serialization writes it (`w8`
when nothing fits). -/
def shortest (n : Nat) : ArgWidth :=
  if n < 24 then imm
  else if n < 2 ^ 8 then w1
  else if n < 2 ^ 16 then w2
  else if n < 2 ^ 32 then w4
  else w8

end ArgWidth

/-- The head of an item of major type `mt` with argument `n` written with
width `w`. -/
def argHead (mt : Nat) (w : ArgWidth) (n : Nat) : List UInt8 :=
  initial mt (w.ai n) :: beBytes w.bytes n

/-- How the length of an array or a map is written. -/
inductive Length where
  | definite (w : ArgWidth)
  | indefinite
  deriving Repr, DecidableEq, Inhabited

namespace Length

/-- The head of an array or map of major type `mt` with `n` entries. -/
def head (mt n : Nat) : Length → List UInt8
  | definite w => argHead mt w n
  | indefinite => [initial mt 31]

/-- What follows the entries: a break for an indefinite length. -/
def trailer : Length → List UInt8
  | definite _ => []
  | indefinite => [0xff]

/-- Whether `n` entries can be written with this length. -/
def fits (n : Nat) : Length → Bool
  | definite w => w.fits n
  | indefinite => true

end Length

/-- A definite-length string: its content, and the width of its length. -/
structure Chunk (α : Type) where
  w : ArgWidth
  val : α
  deriving Repr, Inhabited

/-- A byte string (`α = List UInt8`) or a text string (`α = String`), with
a definite length or as chunks. A text string is split only between code
points (RFC 8949 §3.2.3), so each chunk is a `String`. -/
inductive Str (α : Type) where
  | definite (c : Chunk α)
  | indefinite (cs : List (Chunk α))
  deriving Repr, Inhabited

namespace Str

/-- The chunks of the string; a definite-length string is one. -/
def chunks {α : Type} : Str α → List (Chunk α)
  | definite c => [c]
  | indefinite cs => cs

/-- The bytes of a string of major type `mt`, whose content is written as
`content`. -/
def serialize {α : Type} (mt : Nat) (content : α → List UInt8) : Str α → List UInt8
  | definite c => chunk c
  | indefinite cs => initial mt 31 :: (cs.flatMap chunk ++ [0xff])
where
  chunk (c : Chunk α) : List UInt8 :=
    let b := content c.val
    argHead mt c.w b.length ++ b

/-- The content of the string: a definite-length string's own (not copied),
or the chunks joined. -/
def content {α : Type} (join : List α → α) : Str α → α
  | definite c => c.val
  | indefinite cs => join (cs.map (·.val))

/-- Whether every chunk's length fits its width. -/
def fits {α : Type} (content : α → List UInt8) (s : Str α) : Bool :=
  s.chunks.all fun c => c.w.fits (content c.val).length

end Str

/-- The bytes of a text string. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-- A data item and how it is written. -/
inductive Encoded where
  /-- Major type 0, with the width of its argument. -/
  | uint (w : ArgWidth) (n : Nat)
  /-- Major type 1: `-1 - n`, with the width of its argument. -/
  | nint (w : ArgWidth) (n : Nat)
  | bytes (s : Str (List UInt8))
  | text (s : Str String)
  | array (len : Length) (xs : List Encoded)
  /-- A map, with its entries in the order written. -/
  | map (len : Length) (kvs : List (Encoded × Encoded))
  /-- A tagged item, with the width of the tag number. -/
  | tag (w : ArgWidth) (t : Nat) (v : Encoded)
  | float (w : FloatWidth) (bits : Nat)
  | bool (b : Bool)
  | null
  | undefined
  | simple (n : Nat)
  deriving Repr, Inhabited

namespace Encoded

mutual
/-- The data item. -/
def forget : Encoded → CBOR
  | uint _ n => .uint n
  | nint _ n => .nint n
  | bytes s => .bytes (s.content List.flatten)
  | text s => .text (s.content String.join)
  | array _ xs => .array (forgetList xs)
  | map _ kvs => .map (forgetPairs kvs)
  | tag _ t v => .tag t (forget v)
  | float w bits => .float w bits
  | bool b => .bool b
  | null => .null
  | undefined => .undefined
  | simple n => .simple n

def forgetList : List Encoded → List CBOR
  | [] => []
  | x :: xs => forget x :: forgetList xs

def forgetPairs : List (Encoded × Encoded) → List (CBOR × CBOR)
  | [] => []
  | (k, v) :: kvs => (forget k, forget v) :: forgetPairs kvs
end

mutual
/-- The bytes. -/
def serialize : Encoded → List UInt8
  | uint w n => argHead 0 w n
  | nint w n => argHead 1 w n
  | bytes s => s.serialize 2 id
  | text s => s.serialize 3 utf8
  | array len xs => len.head 4 xs.length ++ (serializeList xs ++ len.trailer)
  | map len kvs => len.head 5 kvs.length ++ (serializePairs kvs ++ len.trailer)
  | tag w t v => argHead 6 w t ++ serialize v
  | float w bits => initial 7 w.ai :: beBytes w.bytes bits
  | bool false => [0xf4]
  | bool true => [0xf5]
  | null => [0xf6]
  | undefined => [0xf7]
  | simple n => if n < 24 then [initial 7 n] else [0xf8, n.toUInt8]

def serializeList : List Encoded → List UInt8
  | [] => []
  | x :: xs => serialize x ++ serializeList xs

def serializePairs : List (Encoded × Encoded) → List UInt8
  | [] => []
  | (k, v) :: kvs => serialize k ++ serialize v ++ serializePairs kvs
end

mutual
/-- Whether every argument fits its width, every float its width, and every
simple value is one that can be written: then the encoding is well-formed. -/
def wellFormed : Encoded → Bool
  | uint w n | nint w n => w.fits n
  | bytes s => s.fits id
  | text s => s.fits utf8
  | array len xs => len.fits xs.length && wellFormedList xs
  | map len kvs => len.fits kvs.length && wellFormedPairs kvs
  | tag w t v => w.fits t && wellFormed v
  | float w bits => bits < 2 ^ (8 * w.bytes)
  | bool _ | null | undefined => true
  | simple n => n < 20 || (32 ≤ n && n < 256)

def wellFormedList : List Encoded → Bool
  | [] => true
  | x :: xs => wellFormed x && wellFormedList xs

def wellFormedPairs : List (Encoded × Encoded) → Bool
  | [] => true
  | (k, v) :: kvs => wellFormed k && wellFormed v && wellFormedPairs kvs
end

end Encoded

/-! ## Preferred serialization -/

/-- A definite-length string with the shortest head. -/
def Str.preferred {α : Type} (content : α → List UInt8) (a : α) : Str α :=
  .definite ⟨ArgWidth.shortest (content a).length, a⟩

mutual
/-- Preferred serialization (RFC 8949 §4.2.1, without sorting map keys):
definite lengths and shortest arguments. -/
def preferred : CBOR → Encoded
  | .uint n => .uint (.shortest n) n
  | .nint n => .nint (.shortest n) n
  | .bytes b => .bytes (.preferred id b)
  | .text s => .text (.preferred utf8 s)
  | .array xs => .array (.definite (.shortest xs.length)) (preferredList xs)
  | .map kvs => .map (.definite (.shortest kvs.length)) (preferredPairs kvs)
  | .tag t v => .tag (.shortest t) t (preferred v)
  | .float w bits => .float w bits
  | .bool b => .bool b
  | .null => .null
  | .undefined => .undefined
  | .simple n => .simple n

def preferredList : List CBOR → List Encoded
  | [] => []
  | x :: xs => preferred x :: preferredList xs

def preferredPairs : List (CBOR × CBOR) → List (Encoded × Encoded)
  | [] => []
  | (k, v) :: kvs => (preferred k, preferred v) :: preferredPairs kvs
end

theorem length_preferredList (xs : List CBOR) : (preferredList xs).length = xs.length := by
  induction xs <;> simp_all [preferredList]

theorem length_preferredPairs (kvs : List (CBOR × CBOR)) :
    (preferredPairs kvs).length = kvs.length := by
  induction kvs with
  | nil => simp [preferredPairs]
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [preferredPairs, ih]

/-! ## Theorems -/

/-- The head of `Encode` is the head with the shortest width. -/
theorem head_eq_argHead (mt n : Nat) : head mt n = argHead mt (.shortest n) n := by
  unfold head argHead ArgWidth.shortest
  repeat' split
  all_goals first | omega | simp [ArgWidth.ai, ArgWidth.bytes, beBytes]

/-- The shortest width fits exactly the arguments that can be written. -/
theorem fits_shortest (n : Nat) : (ArgWidth.shortest n).fits n = decide (n < 2 ^ 64) := by
  unfold ArgWidth.shortest
  repeat' split
  all_goals simp_all [ArgWidth.fits, ArgWidth.bytes]
  all_goals first | omega | rfl

theorem length_utf8 (s : String) : (utf8 s).length = s.toUTF8.size := by
  simp [utf8]

mutual
/-- Preferred serialization encodes the item itself. -/
theorem forget_preferred : ∀ v : CBOR, (preferred v).forget = v
  | .uint _ | .nint _ | .float _ _ | .bool _ | .null | .undefined | .simple _ => rfl
  | .bytes b => by simp [preferred, Str.preferred, Encoded.forget, Str.content]
  | .text s => by simp [preferred, Str.preferred, Encoded.forget, Str.content]
  | .array xs => by simp [preferred, Encoded.forget, forgetList_preferredList xs]
  | .map kvs => by simp [preferred, Encoded.forget, forgetPairs_preferredPairs kvs]
  | .tag t v => by simp [preferred, Encoded.forget, forget_preferred v]

theorem forgetList_preferredList : ∀ xs : List CBOR, Encoded.forgetList (preferredList xs) = xs
  | [] => rfl
  | x :: xs => by
    simp [preferredList, Encoded.forgetList, forget_preferred x, forgetList_preferredList xs]

theorem forgetPairs_preferredPairs :
    ∀ kvs : List (CBOR × CBOR), Encoded.forgetPairs (preferredPairs kvs) = kvs
  | [] => rfl
  | (k, v) :: kvs => by
    simp [preferredPairs, Encoded.forgetPairs, forget_preferred k, forget_preferred v,
      forgetPairs_preferredPairs kvs]
end

mutual
/-- Writing the preferred encoding is what `encode` does. -/
theorem serialize_preferred : ∀ v : CBOR, (preferred v).serialize = encode v
  | .uint n => by simp [preferred, Encoded.serialize, encode, head_eq_argHead]
  | .nint n => by simp [preferred, Encoded.serialize, encode, head_eq_argHead]
  | .bytes b => by
    simp [preferred, Str.preferred, Encoded.serialize, Str.serialize, Str.serialize.chunk, encode,
      head_eq_argHead]
  | .text s => by
    simp [preferred, Str.preferred, Encoded.serialize, Str.serialize, Str.serialize.chunk, encode,
      head_eq_argHead, utf8]
  | .array xs => by
    simp [preferred, Encoded.serialize, encode, head_eq_argHead, Length.head, Length.trailer,
      length_preferredList, serializeList_preferredList xs]
  | .map kvs => by
    simp [preferred, Encoded.serialize, encode, head_eq_argHead, Length.head, Length.trailer,
      length_preferredPairs, serializePairs_preferredPairs kvs]
  | .tag t v => by simp [preferred, Encoded.serialize, encode, head_eq_argHead, serialize_preferred v]
  | .float _ _ => rfl
  | .bool b => by cases b <;> rfl
  | .null | .undefined => rfl
  | .simple _ => rfl

theorem serializeList_preferredList :
    ∀ xs : List CBOR, Encoded.serializeList (preferredList xs) = encodeList xs
  | [] => rfl
  | x :: xs => by
    simp [preferredList, Encoded.serializeList, encodeList, serialize_preferred x,
      serializeList_preferredList xs]

theorem serializePairs_preferredPairs :
    ∀ kvs : List (CBOR × CBOR), Encoded.serializePairs (preferredPairs kvs) = encodePairs kvs
  | [] => rfl
  | (k, v) :: kvs => by
    simp [preferredPairs, Encoded.serializePairs, encodePairs, serialize_preferred k,
      serialize_preferred v, serializePairs_preferredPairs kvs]
end

mutual
/-- The preferred encoding is well-formed exactly when the item can be
written. -/
theorem wellFormed_preferred : ∀ v : CBOR, (preferred v).wellFormed = encodable v
  | .uint n | .nint n => by simp [preferred, Encoded.wellFormed, encodable, fits_shortest]
  | .bytes b => by
    simp [preferred, Str.preferred, Encoded.wellFormed, Str.fits, Str.chunks, encodable,
      fits_shortest]
  | .text s => by
    simp [preferred, Str.preferred, Encoded.wellFormed, Str.fits, Str.chunks, encodable,
      fits_shortest, length_utf8]
  | .array xs => by
    simp [preferred, Encoded.wellFormed, encodable, Length.fits, fits_shortest,
      length_preferredList, wellFormedList_preferredList xs]
  | .map kvs => by
    simp [preferred, Encoded.wellFormed, encodable, Length.fits, fits_shortest,
      length_preferredPairs, wellFormedPairs_preferredPairs kvs]
  | .tag t v => by
    simp [preferred, Encoded.wellFormed, encodable, fits_shortest, wellFormed_preferred v]
  | .float _ _ | .bool _ | .null | .undefined | .simple _ => rfl

theorem wellFormedList_preferredList :
    ∀ xs : List CBOR, Encoded.wellFormedList (preferredList xs) = encodableList xs
  | [] => rfl
  | x :: xs => by
    simp [preferredList, Encoded.wellFormedList, encodableList, wellFormed_preferred x,
      wellFormedList_preferredList xs]

theorem wellFormedPairs_preferredPairs :
    ∀ kvs : List (CBOR × CBOR), Encoded.wellFormedPairs (preferredPairs kvs) = encodablePairs kvs
  | [] => rfl
  | (k, v) :: kvs => by
    simp [preferredPairs, Encoded.wellFormedPairs, encodablePairs, wellFormed_preferred k,
      wellFormed_preferred v, wellFormedPairs_preferredPairs kvs]
end

end Cwytch.CBOR
