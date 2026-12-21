import Cwtch.CBOR.Encode
import Cwtch.CBOR.Float

/-!
# Equality of data items

When two data items are the same item: as `.eq` and `.ne` compare them
(RFC 8610 §3.8.6), and as map keys must differ (RFC 8949 §5.6). This is about
CBOR alone, so the encoding layer can use it as well as the semantics.
-/

namespace Cwtch

/-- Whether two data items are equal as items nested in arrays, maps and tags
are (RFC 8610 §3.8.6): numbers if their values are and both are integers or
both floats; arrays pairwise, in order; maps by their pairs, in any order;
tags by number and content. `fuel` bounds the depth. -/
def CBOR.eqNested : Nat → CBOR → CBOR → Bool
  | 0, _, _ => false
  | fuel + 1, a, b => match a, b with
    | .uint x, .uint y | .nint x, .nint y => x == y
    | .float w x, .float w' y => (w.value x).compare (w'.value y) == some .eq
    | .bytes x, .bytes y => x == y
    | .text x, .text y => x == y
    | .bool x, .bool y => x == y
    | .null, .null | .undefined, .undefined => true
    | .simple x, .simple y => x == y
    | .array xs, .array ys =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => CBOR.eqNested fuel x y
    | .map ps, .map qs =>
      ps.length == qs.length &&
        ps.all fun (k, v) => qs.any fun (k', v') => CBOR.eqNested fuel k k' && CBOR.eqNested fuel v v'
    | .tag n x, .tag m y => n == m && CBOR.eqNested fuel x y
    | _, _ => false

/-- The number of a simple value (RFC 8949 §3.3). -/
def CBOR.simpleNum? : CBOR → Option Nat
  | .bool false => some 20
  | .bool true => some 21
  | .null => some 22
  | .undefined => some 23
  | .simple n => some n
  | _ => none

/-- A key that appears more than once in a map, as data items compare (RFC 8949
§5.6): numbers of different kinds are different keys, floats compare by value.
Equality needs fuel beyond the keys' depth. -/
def CBOR.dupKey? (kvs : List (CBOR × CBOR)) : Option CBOR :=
  go (CBOR.depthPairs kvs + 1) kvs
where
  go (fuel : Nat) : List (CBOR × CBOR) → Option CBOR
    | [] => none
    | (k, _) :: rest => if rest.any (fun (k', _) => CBOR.eqNested fuel k k') then some k else go fuel rest

/-- Whether the keys of a map are distinct (RFC 8949 §5.6). -/
def CBOR.keysDistinct (kvs : List (CBOR × CBOR)) : Bool := (CBOR.dupKey? kvs).isNone

mutual
/-- Whether every map in `v`, at any depth, keys included, has distinct keys:
whether `v` is valid CBOR (RFC 8949 §5.6), whatever schema it is checked
against (ADR 0011). -/
def CBOR.distinct : CBOR → Bool
  | .array xs => CBOR.distinctList xs
  | .map kvs => CBOR.keysDistinct kvs && CBOR.distinctPairs kvs
  | .tag _ v => CBOR.distinct v
  | _ => true

def CBOR.distinctList : List CBOR → Bool
  | [] => true
  | x :: xs => CBOR.distinct x && CBOR.distinctList xs

def CBOR.distinctPairs : List (CBOR × CBOR) → Bool
  | [] => true
  | (k, v) :: kvs => CBOR.distinct k && CBOR.distinct v && CBOR.distinctPairs kvs
end

/-- Whether `v` equals `c` as `.eq` compares them (RFC 8610 §3.8.6): two numbers
by value, whether integers or floats; anything else as `eqNested` does, with
fuel beyond the depth of `c`. -/
def CBOR.eqValue (c v : CBOR) : Bool :=
  match c.numValue?, v.numValue? with
  | some x, some y => x.compare y == some .eq
  | _, _ => CBOR.eqNested (c.depth + 1) c v

end Cwtch
