import Cwtch.CBOR.Float

/-!
# Encoded data items

A data item together with every choice made in writing it (ADR 0010): how
each argument is written, whether arrays, maps and strings have definite or
indefinite lengths, how an indefinite-length string is split into chunks,
and the order of map entries. `forget` gives the data item, `serialize` the
bytes.

The well-formed encodings of a data item are the `Encoded` values that
`forget` maps to it and whose arguments fit their widths (`wellFormed`).

`writeWith o narrow v` is the encoding of `v` that every writer uses:
definite lengths and shortest arguments, map entries sorted in the key order
`o`, and floats narrowed if `narrow`. `preferred` is `writeWith .any false`,
preferred serialization without sorting keys or narrowing floats, which
writes the data item itself (`forget_preferred`); `Cwtch.CBOR.Encode`
serializes it.

Simple values have no choice: below 24 they are in the initial byte, from 32
in the byte after it, and anything else is not well-formed (RFC 8949 §3.3).
Neither do floats, whose width is part of the data item (ADR 0005).
-/

namespace Cwtch.CBOR

/-- `n` as `k` bytes, most significant first (the low `8 * k` bits of `n`). -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n / 256 ^ k % 256).toUInt8 :: beBytes k n

/-- The initial byte of an item: major type `mt`, additional information `ai`. -/
def initial (mt ai : Nat) : UInt8 := (mt * 32 + ai).toUInt8

theorem length_beBytes : ∀ k n : Nat, (beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [beBytes, length_beBytes k n]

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

/-! `forget` with the entries of arrays and maps gathered in an accumulator,
so that it takes no stack on long ones. Compiled code uses it, through
`@[csimp]` (ADR 0003). -/

mutual
/-- As `forget`. -/
def forgetFast : Encoded → CBOR
  | uint _ n => .uint n
  | nint _ n => .nint n
  | bytes s => .bytes (s.content List.flatten)
  | text s => .text (s.content String.join)
  | array _ xs => .array (forgetListGo xs #[])
  | map _ kvs => .map (forgetPairsGo kvs #[])
  | tag _ t v => .tag t (forgetFast v)
  | float w bits => .float w bits
  | bool b => .bool b
  | null => .null
  | undefined => .undefined
  | simple n => .simple n

/-- The data items of `xs`, after `acc`. -/
def forgetListGo : List Encoded → Array CBOR → List CBOR
  | [], acc => acc.toList
  | x :: xs, acc => forgetListGo xs (acc.push (forgetFast x))

/-- The data items of `kvs`, after `acc`. -/
def forgetPairsGo : List (Encoded × Encoded) → Array (CBOR × CBOR) → List (CBOR × CBOR)
  | [], acc => acc.toList
  | (k, v) :: kvs, acc => forgetPairsGo kvs (acc.push (forgetFast k, forgetFast v))
end

mutual
theorem forgetFast_eq : ∀ e : Encoded, forgetFast e = forget e
  | uint _ _ | nint _ _ | bytes _ | text _ | float _ _ | bool _ | null | undefined | simple _ => rfl
  | array _ xs => by simp [forgetFast, forget, forgetListGo_eq xs #[]]
  | map _ kvs => by simp [forgetFast, forget, forgetPairsGo_eq kvs #[]]
  | tag _ _ v => by simp [forgetFast, forget, forgetFast_eq v]

theorem forgetListGo_eq : ∀ (xs : List Encoded) (acc : Array CBOR),
    forgetListGo xs acc = acc.toList ++ forgetList xs
  | [], acc => by simp [forgetListGo, forgetList]
  | x :: xs, acc => by simp [forgetListGo, forgetList, forgetListGo_eq xs, forgetFast_eq x]

theorem forgetPairsGo_eq : ∀ (kvs : List (Encoded × Encoded)) (acc : Array (CBOR × CBOR)),
    forgetPairsGo kvs acc = acc.toList ++ forgetPairs kvs
  | [], acc => by simp [forgetPairsGo, forgetPairs]
  | (k, v) :: kvs, acc => by
    simp [forgetPairsGo, forgetPairs, forgetPairsGo_eq kvs, forgetFast_eq k, forgetFast_eq v]
end

@[csimp] theorem forget_eq_fast : @forget = @forgetFast := by
  funext e
  exact (forgetFast_eq e).symm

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

/-! ## Map key order -/

/-- How map keys must be ordered, by their encodings. -/
inductive KeyOrder where
  | any
  /-- Bytewise lexicographic (RFC 8949 §4.2.1). -/
  | bytewise
  /-- Shorter first, then bytewise (RFC 7049 §3.9, RFC 8949 §4.2.3). -/
  | lengthFirst
  deriving Repr, DecidableEq, Inhabited

/-- Bytewise lexicographic order on encodings, a prefix first. -/
def lexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLe as bs)

namespace KeyOrder

/-- Whether the encoding `a` may come before `b`. -/
def le : KeyOrder → List UInt8 → List UInt8 → Bool
  | any, _, _ => true
  | bytewise, a, b => lexLe a b
  | lengthFirst, a, b => a.length < b.length || (a.length == b.length && lexLe a b)

/-- Whether a list of encodings is in this order. -/
def sorted (o : KeyOrder) : List (List UInt8) → Bool
  | a :: b :: rest => o.le a b && sorted o (b :: rest)
  | _ => true

/-- The first encoding (by index) that comes after one it should come before. -/
def firstUnsorted (o : KeyOrder) : List (List UInt8) → Option Nat
  | a :: b :: rest => if o.le a b then (firstUnsorted o (b :: rest)).map (· + 1) else some 1
  | _ => none

@[simp] theorem sorted_any : ∀ l : List (List UInt8), any.sorted l = true
  | [] | [_] => rfl
  | _ :: b :: rest => by simp [sorted, le, sorted_any (b :: rest)]

def name : KeyOrder → String
  | any => "any"
  | bytewise => "bytewise"
  | lengthFirst => "length-first"

/-- Entries sorted by their keys' encodings, in the order `o`. -/
def sortBy (o : KeyOrder) (kvs : List (Encoded × Encoded)) : List (Encoded × Encoded) :=
  ((kvs.map fun kv => (kv.1.serialize, kv)).mergeSort fun a b => o.le a.1 b.1).map (·.2)

/-- A map's entries in the order `o`, by their keys' encodings. -/
def sortEntries (o : KeyOrder) (kvs : List (Encoded × Encoded)) : List (Encoded × Encoded) :=
  match o with
  | .any => kvs
  | _ => o.sortBy kvs

end KeyOrder

/-! ## Writing data -/

/-- A definite-length string with the shortest head. -/
def Str.preferred {α : Type} (content : α → List UInt8) (a : α) : Str α :=
  .definite ⟨ArgWidth.shortest (content a).length, a⟩

mutual
/-- The encoding of `v` with definite lengths and shortest arguments, map
entries sorted in the key order `o`, and if `narrow`, each float in the
narrowest width that holds it. -/
def writeWith (o : KeyOrder) (narrow : Bool) : CBOR → Encoded
  | .uint n => .uint (.shortest n) n
  | .nint n => .nint (.shortest n) n
  | .bytes b => .bytes (.preferred id b)
  | .text s => .text (.preferred utf8 s)
  | .array xs => .array (.definite (.shortest xs.length)) (writeWithList o narrow xs)
  | .map kvs => .map (.definite (.shortest kvs.length)) (o.sortEntries (writeWithPairs o narrow kvs))
  | .tag t v => .tag (.shortest t) t (writeWith o narrow v)
  | .float w bits => if narrow then .float (w.narrowed bits).1 (w.narrowed bits).2 else .float w bits
  | .bool b => .bool b
  | .null => .null
  | .undefined => .undefined
  | .simple n => .simple n

def writeWithList (o : KeyOrder) (narrow : Bool) : List CBOR → List Encoded
  | [] => []
  | x :: xs => writeWith o narrow x :: writeWithList o narrow xs

def writeWithPairs (o : KeyOrder) (narrow : Bool) : List (CBOR × CBOR) → List (Encoded × Encoded)
  | [] => []
  | (k, v) :: kvs => (writeWith o narrow k, writeWith o narrow v) :: writeWithPairs o narrow kvs
end

/-- Preferred serialization (RFC 8949 §4.2.1, without sorting map keys):
definite lengths and shortest arguments. Floats keep their width. -/
def preferred : CBOR → Encoded := writeWith .any false

theorem length_writeWithList (o : KeyOrder) (narrow : Bool) (xs : List CBOR) :
    (writeWithList o narrow xs).length = xs.length := by
  induction xs <;> simp_all [writeWithList]

theorem length_writeWithPairs (o : KeyOrder) (narrow : Bool) (kvs : List (CBOR × CBOR)) :
    (writeWithPairs o narrow kvs).length = kvs.length := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [writeWithPairs, ih]

theorem length_utf8 (s : String) : (utf8 s).length = s.toUTF8.size := by
  simp [utf8]

mutual
theorem forget_writeWith_any : ∀ v : CBOR, (writeWith .any false v).forget = v
  | .uint _ | .nint _ | .float _ _ | .bool _ | .null | .undefined | .simple _ => rfl
  | .bytes b => by simp [writeWith, Str.preferred, Encoded.forget, Str.content]
  | .text s => by simp [writeWith, Str.preferred, Encoded.forget, Str.content]
  | .array xs => by simp [writeWith, Encoded.forget, forgetList_writeWithList xs]
  | .map kvs => by
    simp [writeWith, KeyOrder.sortEntries, Encoded.forget, forgetPairs_writeWithPairs kvs]
  | .tag t v => by simp [writeWith, Encoded.forget, forget_writeWith_any v]

theorem forgetList_writeWithList :
    ∀ xs : List CBOR, Encoded.forgetList (writeWithList .any false xs) = xs
  | [] => rfl
  | x :: xs => by
    simp [writeWithList, Encoded.forgetList, forget_writeWith_any x, forgetList_writeWithList xs]

theorem forgetPairs_writeWithPairs :
    ∀ kvs : List (CBOR × CBOR), Encoded.forgetPairs (writeWithPairs .any false kvs) = kvs
  | [] => rfl
  | (k, v) :: kvs => by
    simp [writeWithPairs, Encoded.forgetPairs, forget_writeWith_any k, forget_writeWith_any v,
      forgetPairs_writeWithPairs kvs]
end

/-- Preferred serialization encodes the item itself. -/
theorem forget_preferred (v : CBOR) : (preferred v).forget = v := forget_writeWith_any v

end Cwtch.CBOR
