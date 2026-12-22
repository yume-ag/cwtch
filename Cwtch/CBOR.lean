import Cwtch.Util

/-!
# CBOR data items

The abstract data model of CBOR (RFC 8949 §2), without the binary encoding.
Validation works on this tree, so the encoding is a separate concern.

Floats are kept as their IEEE 754 bit pattern and the width they were encoded
with, so equality is exact and data can be written as it was read (ADR 0005);
`Cwtch.CBOR.Float` gives their values. In CDDL, `float16`, `float32` and
`float64` are sets of values, not widths. The simple values
`false`, `true`, `null` and `undefined` have constructors of their own;
`simple n` is any other.
-/

namespace Cwtch

/-- The width of a float's encoding: half, single or double precision. -/
inductive FloatWidth where
  | half
  | single
  | double
  deriving Repr, DecidableEq, Inhabited

/-- The bytes of the bit pattern. -/
def FloatWidth.bytes : FloatWidth → Nat
  | .half => 2
  | .single => 4
  | .double => 8

/-- The CDDL name of floats of this width. -/
def FloatWidth.name : FloatWidth → String
  | .half => "float16"
  | .single => "float32"
  | .double => "float64"

/-- The additional information of the initial byte (major type 7). -/
def FloatWidth.ai : FloatWidth → Nat
  | .half => 25
  | .single => 26
  | .double => 27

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
  /-- Major type 7: a float, as its IEEE 754 bit pattern (`bits` is below
  `2 ^ (8 * w.bytes)`). -/
  | float (w : FloatWidth) (bits : Nat)
  | bool (b : Bool)
  | null
  | undefined
  /-- Major type 7: a simple value other than `false`, `true`, `null` and
  `undefined`: 0 to 19, or 32 to 255 (RFC 8949 §3.3). -/
  | simple (n : Nat)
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

end CBOR
end Cwtch
