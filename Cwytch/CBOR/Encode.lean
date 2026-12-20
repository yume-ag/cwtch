import Cwytch.CBOR

/-!
# Encoding CBOR

Writes data items in the binary encoding of RFC 8949, always with definite
lengths and the shortest form of each argument (the "preferred
serialization" of RFC 8949 §4.2.1).

An argument (an integer, a length or a tag number) must be below 2^64 to be
written; `Encodable` checks that for a whole item. `Cwytch.CBOR.RoundTrip`
proves that decoding what this writes gives back the item.
-/

namespace Cwytch.CBOR

/-- `n` as `k` bytes, most significant first (the low `8 * k` bits of `n`). -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n / 256 ^ k % 256).toUInt8 :: beBytes k n

/-- The initial byte of an item: major type `mt`, additional information `ai`. -/
def initial (mt ai : Nat) : UInt8 := (mt * 32 + ai).toUInt8

/-- The head of an item: its major type, and its argument in the shortest form. -/
def head (mt n : Nat) : List UInt8 :=
  if n < 24 then [initial mt n]
  else if n < 2 ^ 8 then initial mt 24 :: beBytes 1 n
  else if n < 2 ^ 16 then initial mt 25 :: beBytes 2 n
  else if n < 2 ^ 32 then initial mt 26 :: beBytes 4 n
  else initial mt 27 :: beBytes 8 n

mutual
/-- The encoding of a data item. -/
def encode : CBOR → List UInt8
  | .uint n => head 0 n
  | .nint n => head 1 n
  | .bytes b => head 2 b.length ++ b
  | .text s => let u := s.toUTF8; head 3 u.size ++ u.data.toList
  | .array xs => head 4 xs.length ++ encodeList xs
  | .map kvs => head 5 kvs.length ++ encodePairs kvs
  | .tag t v => head 6 t ++ encode v
  | .float w bits => initial 7 w.ai :: beBytes w.bytes bits
  | .bool false => [0xf4]
  | .bool true => [0xf5]
  | .null => [0xf6]
  | .undefined => [0xf7]
  | .simple n => if n < 24 then [initial 7 n] else [0xf8, n.toUInt8]

def encodeList : List CBOR → List UInt8
  | [] => []
  | x :: xs => encode x ++ encodeList xs

def encodePairs : List (CBOR × CBOR) → List UInt8
  | [] => []
  | (k, v) :: kvs => encode k ++ encode v ++ encodePairs kvs
end

/-- The encoding of a data item, as bytes. -/
def encodeBytes (v : CBOR) : ByteArray := ⟨(encode v).toArray⟩

mutual
/-- Whether every argument in the item (integers, lengths, tag numbers) is
below 2^64, so that it can be written. -/
def encodable : CBOR → Bool
  | .uint n | .nint n => n < 2 ^ 64
  | .bytes b => b.length < 2 ^ 64
  | .text s => s.toUTF8.size < 2 ^ 64
  | .array xs => xs.length < 2 ^ 64 && encodableList xs
  | .map kvs => kvs.length < 2 ^ 64 && encodablePairs kvs
  | .tag t v => t < 2 ^ 64 && encodable v
  | .float w bits => bits < 2 ^ (8 * w.bytes)
  | .bool _ | .null | .undefined => true
  | .simple n => n < 20 || (32 ≤ n && n < 256)

def encodableList : List CBOR → Bool
  | [] => true
  | x :: xs => encodable x && encodableList xs

def encodablePairs : List (CBOR × CBOR) → Bool
  | [] => true
  | (k, v) :: kvs => encodable k && encodable v && encodablePairs kvs
end

mutual
/-- How deeply arrays, maps and tags nest in an item, counting the item. -/
def depth : CBOR → Nat
  | .array xs => depthList xs + 1
  | .map kvs => depthPairs kvs + 1
  | .tag _ v => depth v + 1
  | _ => 1

def depthList : List CBOR → Nat
  | [] => 0
  | x :: xs => max (depth x) (depthList xs)

def depthPairs : List (CBOR × CBOR) → Nat
  | [] => 0
  | (k, v) :: kvs => max (max (depth k) (depth v)) (depthPairs kvs)
end

end Cwytch.CBOR
