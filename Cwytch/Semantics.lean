import Cwytch.CBOR
import Cwytch.CBOR.Decode
import Cwytch.Ast

/-!
# What a schema means

`HasTy S t v` says the data item `v` matches type `t` under schema `S`. This is
the specification; the validator in `Cwytch.Validator` is proved sound
against it.

Groups are read in two ways:

* in an array, `ArrG S g xs ys` says `g` matches a prefix of `xs`, leaving `ys`;
* in a map, `MapG S g kvs rest` says `g` matches some of the entries `kvs`,
  in any order, leaving `rest`.

A container matches when nothing is left over.

What a byte string under `.cbor` or `.cborseq` holds is defined by the decoder
(`CBOR.decodeContent`): the semantics says "these bytes decode to an item
matching the type". `Cwytch.CBOR.RoundTrip` proves the decoder reads back
what the encoder writes.

Simplifications against RFC 8610: map keys are not required to be distinct,
and there are no cuts (`^`), so a map entry may be matched by any group entry
whose key and value fit.
-/

namespace Cwytch

/-- Number of bytes needed to write `n` big-endian (0 for 0). -/
def byteLen (n : Nat) : Nat :=
  if n = 0 then 0 else byteLen (n / 256) + 1
decreasing_by omega

/-- `Pick x xs ys`: removing one occurrence of `x` from `xs` gives `ys`. -/
inductive Pick {α : Type} : α → List α → List α → Prop
  | head : Pick x (x :: xs) xs
  | tail : Pick x xs ys → Pick x (y :: xs) (y :: ys)

mutual
inductive HasTy (S : Schema) : Ty → CBOR → Prop
  | any : HasTy S .any v
  | uint : HasTy S .uint (.uint n)
  | nint : HasTy S .nint (.nint n)
  | tstr : HasTy S .tstr (.text s)
  | bstr : HasTy S .bstr (.bytes b)
  | bool : HasTy S .bool (.bool b)
  | null : HasTy S .null .null
  | undefined : HasTy S .undefined .undefined
  | intLit : v.toInt? = some i → HasTy S (.intLit i) v
  | textLit : HasTy S (.textLit s) (.text s)
  | bytesLit : HasTy S (.bytesLit b) (.bytes b)
  | boolLit : HasTy S (.boolLit b) (.bool b)
  | range : v.toInt? = some i → lo ≤ i → i ≤ hi → HasTy S (.range lo hi) v
  | sizeBytes : HasTy S t (.bytes b) → lo ≤ b.length → b.length ≤ hi →
      HasTy S (.size t lo hi) (.bytes b)
  | sizeText : HasTy S t (.text s) → lo ≤ s.utf8ByteSize → s.utf8ByteSize ≤ hi →
      HasTy S (.size t lo hi) (.text s)
  /-- A `uint` that fits in `hi` bytes fits in any size from `lo` to `hi`. -/
  | sizeUInt : HasTy S t (.uint n) → lo ≤ hi → byteLen n ≤ hi →
      HasTy S (.size t lo hi) (.uint n)
  /-- What a `.cbor` byte string holds is what the decoder reads from it. -/
  | cbor : HasTy S base (.bytes b) → CBOR.decodeContent seq b = some w → HasTy S inner w →
      HasTy S (.cbor base inner seq) (.bytes b)
  | ref : S.type? n args = some t → HasTy S t v → HasTy S (.ref n args) v
  | altL : HasTy S a v → HasTy S (.alt a b) v
  | altR : HasTy S b v → HasTy S (.alt a b) v
  | array : ArrG S g xs [] → HasTy S (.array g) (.array xs)
  | map : MapG S g kvs [] → HasTy S (.map g) (.map kvs)
  | tag : HasTy S t v → HasTy S (.tag n t) (.tag n v)

/-- `ArrReps S t k xs ys`: exactly `k` items of type `t` start `xs`, then `ys`. -/
inductive ArrReps (S : Schema) : Ty → Nat → List CBOR → List CBOR → Prop
  | zero : ArrReps S t 0 xs xs
  | succ : HasTy S t x → ArrReps S t k xs ys → ArrReps S t (k + 1) (x :: xs) ys

inductive ArrG (S : Schema) : Group → List CBOR → List CBOR → Prop
  | empty : ArrG S .empty xs xs
  | entry : ArrReps S t k xs ys → o.allows k → ArrG S (.entry o l t) xs ys
  | kv : ArrReps S v k xs ys → o.allows k → ArrG S (.kv o key v cut) xs ys
  | seq : ArrG S a xs ys → ArrG S b ys zs → ArrG S (.seq a b) xs zs
  | altL : ArrG S a xs ys → ArrG S (.alt a b) xs ys
  | altR : ArrG S b xs ys → ArrG S (.alt a b) xs ys
  | ref : S.group? n args = some g → ArrG S g xs ys → ArrG S (.ref n args) xs ys

/-- `MapReps S k v n kvs rest`: `n` entries of `kvs` with a key of type `k`
and a value of type `v` can be taken out, leaving `rest`. -/
inductive MapReps (S : Schema) : Ty → Ty → Nat → List (CBOR × CBOR) → List (CBOR × CBOR) → Prop
  | zero : MapReps S k v 0 kvs kvs
  | succ : Pick (a, b) kvs kvs' → HasTy S k a → HasTy S v b →
      MapReps S k v n kvs' rest → MapReps S k v (n + 1) kvs rest

inductive MapG (S : Schema) : Group → List (CBOR × CBOR) → List (CBOR × CBOR) → Prop
  | empty : MapG S .empty kvs kvs
  | entry : MapReps S (.textLit l) t n kvs rest → o.allows n →
      MapG S (.entry o (some l) t) kvs rest
  | kv : MapReps S k v n kvs rest → o.allows n → MapG S (.kv o k v cut) kvs rest
  | seq : MapG S a kvs kvs' → MapG S b kvs' rest → MapG S (.seq a b) kvs rest
  | altL : MapG S a kvs rest → MapG S (.alt a b) kvs rest
  | altR : MapG S b kvs rest → MapG S (.alt a b) kvs rest
  | ref : S.group? n args = some g → MapG S g kvs rest → MapG S (.ref n args) kvs rest
end

/-- `v` is valid for the schema: it matches the root rule. -/
def Valid (S : Schema) (v : CBOR) : Prop := HasTy S (.ref S.root []) v

end Cwytch
