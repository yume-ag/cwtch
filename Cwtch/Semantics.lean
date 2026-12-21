import Cwtch.CBOR
import Cwtch.CBOR.Decode
import Cwtch.Ast
import Cwtch.CBOR.Encode

/-!
# What a schema means

Matching follows RFC 8610, whose Appendix A defines it as a parsing
expression grammar (PEG); see ADR 0004.

* A repetition is greedy: it takes as many items as match, up to its upper
  bound, and only then checks its lower bound. `[* uint, uint]` matches
  nothing.
* A choice of groups is ordered: `a // b` tries `b` only if `a` fails, and a
  sequence never goes back into an earlier part.
* In a map (§3.5.3), each pick takes, out of the remaining members, the first
  one in the map's order whose key and value match.
* A cut (§3.5.4: `^ =>`, or a `:` key) locks in the first member whose key
  matches; if its value then doesn't match, the whole map fails.

Since a greedy repetition stops at an item that does *not* match, each
judgement relates its input to an outcome, rather than holding only when
matching succeeds:

* `Matches S t v b`: matching `v` against type `t` gives `b`;
* `ArrMatch S g xs o`: matching group `g` against the start of the array
  items `xs` leaves `some rest`, or fails (`none`);
* `MapMatch S g kvs r`: matching `g` against the members `kvs` of a map
  leaves `.ok rest`, fails (`.fail`), or hits a cut (`.cut`).

The rules follow the order in which a matcher looks at things (in `a / b`,
`b` only if `a` gives `false`), so that `Cwtch.Validator` can compute each
outcome. A rule set that refers to itself without end (`a = a`) gives no
outcome at all.

What a byte string under `.cbor` or `.cborseq` holds is defined by the decoder
(`CBOR.decodeContent`). `Cwtch.CBOR.RoundTrip` proves the decoder reads back
what the encoder writes.

A map whose keys aren't distinct as data items (RFC 8949 §5.6) matches no map
type.

The judgements are data (in `Type`), not propositions: a derivation records
why matching gave its outcome, and failures have derivations as much as
successes do. `Cwtch.Soundness` builds one from the validator's result, and
explanations render them (ADR 0009). Where only the fact matters, it is
`Nonempty`, as in `Valid`.
-/

namespace Cwtch

/-- Number of bytes needed to write `n` big-endian (0 for 0). -/
def byteLen (n : Nat) : Nat :=
  if n = 0 then 0 else byteLen (n / 256) + 1
decreasing_by omega

/-- The types that are matched without looking inside the item. -/
def Ty.isPrim : Ty → Bool
  | .any | .nothing _ | .eqVal _ | .simpleIn .. | .uint | .nint | .tstr | .bstr | .bool | .null | .undefined
  | .intLit _ | .textLit _ | .bytesLit _ | .boolLit _ | .range _ _ | .rangeOf _ _ _
  | .sizeIn _ _ | .cmp _ _ | .neVal _ | .regexp _ _ | .floatW _ | .floatLit _ | .rangeF _ _ _ => true
  | _ => false

/-- Whether the float `w bits` has the value `n`. A float literal is resolved to
its nearest double (ADR 0005), so this is exact. -/
def floatEq (w : FloatWidth) (bits : Nat) : Num → Bool := fun n =>
  (w.value bits).compare (.num n) == some .eq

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

/-- The size condition of `.size (lo .. hi)`: for a string its length in bytes, and
for a `uint` the number of bytes it fits in (at most `hi`). -/
def sizeOk (lo hi : Nat) : CBOR → Bool
  | .bytes b => lo ≤ b.length && b.length ≤ hi
  | .text s => lo ≤ s.utf8ByteSize && s.utf8ByteSize ≤ hi
  | .uint n => lo ≤ hi && byteLen n ≤ hi
  | _ => false

/-- Whether `v` matches a type for which `isPrim` holds. -/
def primMatch : Ty → CBOR → Bool
  | .any, _ => true
  | .simpleIn lo hi, v => match v.simpleNum? with
    | some n => lo ≤ n && n ≤ hi
    | none => false
  | .eqVal c, v => c.eqValue v
  | .neVal c, v => !c.eqValue v
  | .uint, .uint _ => true
  | .nint, .nint _ => true
  | .tstr, .text _ => true
  | .bstr, .bytes _ => true
  | .bool, .bool _ => true
  | .null, .null => true
  | .undefined, .undefined => true
  | .intLit i, v => v.toInt? == some i
  | .textLit s, .text s' => s == s'
  | .bytesLit b, .bytes b' => b == b'
  | .boolLit b, .bool b' => b == b'
  | .range lo hi, v => match v.toInt? with
    | some i => decide (lo ≤ i) && decide (i ≤ hi)
    | none => false
  | .rangeOf (.intLit lo) (.intLit hi) incl, v => match v.toInt? with
    | some i => decide (lo ≤ i) && (if incl then decide (i ≤ hi) else decide (i < hi))
    | none => false
  -- Numbers are compared by value, exactly; NaN satisfies none of these.
  | .cmp op n, .float w bits => match (w.value bits).compare (.num n) with
    | some o => op.holds o
    | none => false
  | .cmp op n, v => match v.toInt? with
    | some i => op.holds ((FloatVal.num (.ofInt i)).compare (.num n) |>.getD .eq)
    | none => false
  | .floatW w, .float w' bits => (w'.value bits).fits w
  | .floatLit n, .float w bits => floatEq w bits n
  | .rangeF lo hi incl, .float w bits =>
    let v := w.value bits
    match v.compare (.num lo), v.compare (.num hi) with
    | some l, some h => l != .lt && (if incl then h != .gt else h == .lt)
    | _, _ => false
  | .sizeIn lo hi, v => sizeOk lo hi v
  | .regexp _ r, .text s => r.matches s
  | _, _ => false

/-- The numbers of the bits set in `n`, from bit `k` on, low to high. `fuel`
bounds the steps: it stops when `n` is 0, so `n + 1` is plenty. -/
def natBits : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, n, k =>
    if n = 0 then [] else (if n % 2 = 1 then [k] else []) ++ natBits fuel (n / 2) (k + 1)

/-- The numbers of the bits set in a uint or a byte string, as `.bits` counts
them (RFC 8610 §3.8.2: bit `n` of a byte string is `str[n >> 3] & (1 << (n & 7))`),
or `none` for other items. -/
def setBits : CBOR → Option (List Nat)
  | .uint n => some (natBits (n + 1) n 0)
  | .bytes b => some ((b.zipIdx 0).flatMap fun (x, i) => natBits 8 x.toNat (8 * i))
  | _ => none

/-- What is left of a repetition's upper bound after one more item. -/
def Occ.dec : Option Nat → Option Nat
  | some n => some (n - 1)
  | none => none

/-- Whether an array group's outcome means the whole array matched. -/
def arrDone : Option (List CBOR) → Bool
  | some [] => true
  | _ => false

/-- The outcome of matching a group against the members of a map. -/
inductive MapOut where
  | ok (rest : List (CBOR × CBOR))
  | fail
  /-- A cut: the whole map fails, whatever choices are left. -/
  | cut

/-- Whether a map group's outcome means the whole map matched. -/
def MapOut.done : MapOut → Bool
  | .ok [] => true
  | _ => false

/-- The outcome of picking a member out of a map. -/
inductive PickOut where
  /-- A member was taken out, leaving `rest`. -/
  | found (rest : List (CBOR × CBOR))
  /-- No member to pick. -/
  | none
  /-- With a cut, the first member whose key matches has a value that doesn't. -/
  | cut

/-- Put back a member that was passed over. -/
def PickOut.cons (p : CBOR × CBOR) : PickOut → PickOut
  | .found rest => .found (p :: rest)
  | r => r

/-- A map group entry's outcome, from its repetition's: `none` for a cut, or
how many members it took and what is left. -/
def repsOut (o : Occ) : Option (Nat × List (CBOR × CBOR)) → MapOut
  | none => .cut
  | some (n, rest) => if o.lo ≤ n then .ok rest else .fail

mutual
inductive Matches (S : Schema) : Ty → CBOR → Bool → Type
  | prim : t.isPrim = true → Matches S t v (primMatch t v)
  /-- What a `.cbor` byte string holds is what the decoder reads from it. It is
  a data item of its own, so it must be valid CBOR too (ADR 0011). -/
  | cbor : CBOR.decodeContent seq b = some w → w.distinct = true → Matches S inner w r →
      Matches S (.cborOf inner seq) (.bytes b) r
  | cborUndecodable : CBOR.decodeContent seq b = none → Matches S (.cborOf inner seq) (.bytes b) false
  | cborDup : CBOR.decodeContent seq b = some w → w.distinct = false →
      Matches S (.cborOf inner seq) (.bytes b) false
  | cborOther : (∀ b, v ≠ .bytes b) → Matches S (.cborOf inner seq) v false
  | ref : S.type? n args = some t → Matches S t v r → Matches S (.ref n args) v r
  | refNone : S.type? n args = none → Matches S (.ref n args) v false
  | param : Matches S (.param i) v false
  | altL : Matches S a v true → Matches S (.alt a b) v true
  | altR : Matches S a v false → Matches S b v r → Matches S (.alt a b) v r
  | array : ArrMatch S g xs o → Matches S (.array g) (.array xs) (arrDone o)
  | arrayOther : (∀ xs, v ≠ .array xs) → Matches S (.array g) v false
  | map : MapMatch S g kvs r → Matches S (.map g) (.map kvs) r.done
  | mapOther : (∀ kvs, v ≠ .map kvs) → Matches S (.map g) v false
  | tagIn : primMatch num (.uint n) = true → Matches S t v r → Matches S (.tagIn num t) (.tag n v) r
  | tagInOther : primMatch num (.uint n) = false → Matches S (.tagIn num t) (.tag n v) false
  | tagInNot : (∀ m w, v ≠ .tag m w) → Matches S (.tagIn num t) v false
  | andL : Matches S a v false → Matches S (.and a b) v false
  | and : Matches S a v true → Matches S b v r → Matches S (.and a b) v r
  | bitsOther : setBits v = none → Matches S (.bitsOf ctl) v false
  | bits : setBits v = some ns → BitsOk S ctl ns r → Matches S (.bitsOf ctl) v r

/-- `BitsOk S ctl ns r`: whether each of the bit numbers `ns` matches `ctl`. -/
inductive BitsOk (S : Schema) : Ty → List Nat → Bool → Type
  | nil : BitsOk S ctl [] true
  | ok : Matches S ctl (.uint n) true → BitsOk S ctl ns r → BitsOk S ctl (n :: ns) r
  | bad : Matches S ctl (.uint n) false → BitsOk S ctl (n :: ns) false

/-- `ArrReps S t allow xs k rest`: greedily, the first `k` items of `xs` match
`t` (at most `allow` of them), leaving `rest`. -/
inductive ArrReps (S : Schema) : Ty → Option Nat → List CBOR → Nat → List CBOR → Type
  | full : ArrReps S t (some 0) xs 0 xs
  | nil : allow ≠ some 0 → ArrReps S t allow [] 0 []
  | stop : allow ≠ some 0 → Matches S t x false → ArrReps S t allow (x :: xs) 0 (x :: xs)
  | step : allow ≠ some 0 → Matches S t x true → ArrReps S t (Occ.dec allow) xs k rest →
      ArrReps S t allow (x :: xs) (k + 1) rest

inductive ArrMatch (S : Schema) : Group → List CBOR → Option (List CBOR) → Type
  | empty : ArrMatch S .empty xs (some xs)
  | entry : ArrReps S t o.hi xs k rest →
      ArrMatch S (.entry o l t) xs (if o.lo ≤ k then some rest else none)
  | kv : ArrReps S v o.hi xs k rest →
      ArrMatch S (.kv o key v cut) xs (if o.lo ≤ k then some rest else none)
  | seq : ArrMatch S a xs (some ys) → ArrMatch S b ys r → ArrMatch S (.seq a b) xs r
  | seqFail : ArrMatch S a xs none → ArrMatch S (.seq a b) xs none
  | altL : ArrMatch S a xs (some ys) → ArrMatch S (.alt a b) xs (some ys)
  | altR : ArrMatch S a xs none → ArrMatch S b xs r → ArrMatch S (.alt a b) xs r
  | ref : S.group? n args = some g → ArrMatch S g xs r → ArrMatch S (.ref n args) xs r
  | refNone : S.group? n args = none → ArrMatch S (.ref n args) xs none
  | rep : ArrGReps S g o.lo o.hi xs r → ArrMatch S (.rep o g) xs r

/-- `ArrGReps S g lo allow xs r`: greedily, `g` repeated at most `allow` times
from the start of `xs`, needing `lo` more. A match that consumes nothing ends
the repetition: matching again would give the same, so `lo` can be met. -/
inductive ArrGReps (S : Schema) : Group → Nat → Option Nat → List CBOR → Option (List CBOR) → Type
  | full : ArrGReps S g lo (some 0) xs (if lo = 0 then some xs else none)
  | stop : allow ≠ some 0 → ArrMatch S g xs none →
      ArrGReps S g lo allow xs (if lo = 0 then some xs else none)
  | empty : allow ≠ some 0 → ArrMatch S g xs (some ys) → xs.length ≤ ys.length →
      ArrGReps S g lo allow xs (some xs)
  | step : allow ≠ some 0 → ArrMatch S g xs (some ys) → ys.length < xs.length →
      ArrGReps S g (lo - 1) (Occ.dec allow) ys r → ArrGReps S g lo allow xs r

/-- `MapPick S k v cut kvs r`: picking a member for the entry `k => v` out of
`kvs`. The key of each member is looked at first, and its value only if the
key matches. -/
inductive MapPick (S : Schema) : Ty → Ty → Bool → List (CBOR × CBOR) → PickOut → Type
  | nil : MapPick S k v cut [] .none
  | hit : Matches S k a true → Matches S v b true → MapPick S k v cut ((a, b) :: kvs) (.found kvs)
  | cut : Matches S k a true → Matches S v b false → MapPick S k v true ((a, b) :: kvs) .cut
  | skipKey : Matches S k a false → MapPick S k v cut kvs r →
      MapPick S k v cut ((a, b) :: kvs) (r.cons (a, b))
  | skipValue : Matches S k a true → Matches S v b false → MapPick S k v false kvs r →
      MapPick S k v false ((a, b) :: kvs) (r.cons (a, b))

/-- `MapReps S k v cut allow kvs r`: greedily picking members for `k => v`, at
most `allow` of them: `some (n, rest)` after `n` picks, or `none` on a cut. -/
inductive MapReps (S : Schema) :
    Ty → Ty → Bool → Option Nat → List (CBOR × CBOR) → Option (Nat × List (CBOR × CBOR)) → Type
  | full : MapReps S k v cut (some 0) kvs (some (0, kvs))
  | stop : allow ≠ some 0 → MapPick S k v cut kvs .none → MapReps S k v cut allow kvs (some (0, kvs))
  | cut : allow ≠ some 0 → MapPick S k v cut kvs .cut → MapReps S k v cut allow kvs none
  | step : allow ≠ some 0 → MapPick S k v cut kvs (.found kvs') →
      MapReps S k v cut (Occ.dec allow) kvs' r →
      MapReps S k v cut allow kvs (r.map fun (n, rest) => (n + 1, rest))

inductive MapMatch (S : Schema) : Group → List (CBOR × CBOR) → MapOut → Type
  | empty : MapMatch S .empty kvs (.ok kvs)
  /-- `label: t` is the key `"label"`, with a cut. -/
  | entry : MapReps S (.textLit l) t true o.hi kvs r → MapMatch S (.entry o (some l) t) kvs (repsOut o r)
  | entryNoKey : MapMatch S (.entry o none t) kvs .fail
  | kv : MapReps S k v cut o.hi kvs r → MapMatch S (.kv o k v cut) kvs (repsOut o r)
  | seq : MapMatch S a kvs (.ok kvs') → MapMatch S b kvs' r → MapMatch S (.seq a b) kvs r
  | seqFail : MapMatch S a kvs .fail → MapMatch S (.seq a b) kvs .fail
  | seqCut : MapMatch S a kvs .cut → MapMatch S (.seq a b) kvs .cut
  | altL : MapMatch S a kvs (.ok rest) → MapMatch S (.alt a b) kvs (.ok rest)
  | altCut : MapMatch S a kvs .cut → MapMatch S (.alt a b) kvs .cut
  | altR : MapMatch S a kvs .fail → MapMatch S b kvs r → MapMatch S (.alt a b) kvs r
  | ref : S.group? n args = some g → MapMatch S g kvs r → MapMatch S (.ref n args) kvs r
  | refNone : S.group? n args = none → MapMatch S (.ref n args) kvs .fail
  | rep : MapGReps S g o.lo o.hi kvs r → MapMatch S (.rep o g) kvs r

/-- `MapGReps S g lo allow kvs r`: as `ArrGReps`, for the members of a map; a
cut inside `g` fails the whole map. -/
inductive MapGReps (S : Schema) : Group → Nat → Option Nat → List (CBOR × CBOR) → MapOut → Type
  | full : MapGReps S g lo (some 0) kvs (if lo = 0 then .ok kvs else .fail)
  | stop : allow ≠ some 0 → MapMatch S g kvs .fail →
      MapGReps S g lo allow kvs (if lo = 0 then .ok kvs else .fail)
  | cut : allow ≠ some 0 → MapMatch S g kvs .cut → MapGReps S g lo allow kvs .cut
  | empty : allow ≠ some 0 → MapMatch S g kvs (.ok kvs') → kvs.length ≤ kvs'.length →
      MapGReps S g lo allow kvs (.ok kvs)
  | step : allow ≠ some 0 → MapMatch S g kvs (.ok kvs') → kvs'.length < kvs.length →
      MapGReps S g (lo - 1) (Occ.dec allow) kvs' r → MapGReps S g lo allow kvs r
end

/-- `v` is valid for the schema: it is valid CBOR, with distinct keys in every
map (RFC 8949 §5.6), and it matches the root rule. Matching itself doesn't
look at keys being distinct: it is a condition on the data, checked once
(ADR 0011). -/
def Valid (S : Schema) (v : CBOR) : Prop :=
  v.distinct = true ∧ Nonempty (Matches S (.ref S.root []) v true)

end Cwtch
