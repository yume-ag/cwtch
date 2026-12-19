/-!
# CBOR data items

The abstract data model of CBOR (RFC 8949 §2), without the binary encoding.
Validation works on this tree, so the encoding is a separate concern.

Not yet covered: floats and simple values other than `false`, `true`, `null`
and `undefined`. Floats are left out because `Float` has no decidable equality.
-/

namespace Cwytch

inductive CBOR where
  /-- Major type 0: an unsigned integer. -/
  | uint (n : Nat)
  /-- Major type 1: the negative integer `-1 - n`. -/
  | nint (n : Nat)
  /-- Major type 2: a byte string. -/
  | bytes (b : List UInt8)
  /-- Major type 3: a text string. -/
  | text (s : String)
  /-- Major type 4: an array. -/
  | array (xs : List CBOR)
  /-- Major type 5: a map, as its list of entries in encoded order. -/
  | map (kvs : List (CBOR × CBOR))
  /-- Major type 6: a tagged item. -/
  | tag (t : Nat) (v : CBOR)
  | bool (b : Bool)
  | null
  | undefined
  deriving Repr, Inhabited

namespace CBOR

/-- The integer a `uint` or `nint` denotes. -/
def toInt? : CBOR → Option Int
  | uint n => some n
  | nint n => some (-1 - n)
  | _ => none

/-- Embed an integer, choosing the major type CBOR would. -/
def ofInt (i : Int) : CBOR :=
  if 0 ≤ i then uint i.toNat else nint (-1 - i).toNat

instance : OfNat CBOR n := ⟨uint n⟩
instance : Coe String CBOR := ⟨text⟩
instance : Coe Bool CBOR := ⟨bool⟩

end CBOR
end Cwytch
