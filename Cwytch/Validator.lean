import Cwytch.Semantics

/-!
# An executable validator

Computes the outcomes of `Cwytch.Semantics`: PEG matching, with greedy
repetition, ordered choice, map picks and cuts (ADR 0004). There is no
search: each group gives one outcome.

Rules can be recursive, so the checker takes fuel. Running out of fuel gives
`none`, which is kept apart from a `false` result: treating it as "doesn't
match" would change what a greedy repetition or an ordered choice does next.
`validate` accepts only when the outcome is `some true`, so it is sound for
any fuel.

The helpers for repetitions take the type check as a function, so that each
function here recurses on one argument (fuel, a list, or a budget), and the
kernel can evaluate `validate` (for `decide +kernel`).
-/

namespace Cwytch

/-- Greedily, how many items from the start of `xs` satisfy `f` (at most
`allow`), and what is left. `none` if `f` runs out of fuel. -/
def arrReps (f : CBOR → Option Bool) : Option Nat → List CBOR → Option (Nat × List CBOR)
  | _, [] => some (0, [])
  | allow, x :: xs =>
    if allow = some 0 then some (0, x :: xs) else do
    if ← f x then
      let (k, r) ← arrReps f (Occ.dec allow) xs
      return (k + 1, r)
    else return (0, x :: xs)

/-- Pick a member out of a map for an entry whose key satisfies `fk` and
value `fv`: the first member whose key and value match. With `cut`, the
first member whose key matches is the one, and if its value doesn't, that is
a cut. -/
def mapPick (fk fv : CBOR → Option Bool) (cut : Bool) : List (CBOR × CBOR) → Option PickOut
  | [] => some .none
  | (a, b) :: kvs => do
    if ← fk a then
      if ← fv b then return .found kvs
      else if cut then return .cut
      else return (← mapPick fk fv cut kvs).cons (a, b)
    else return (← mapPick fk fv cut kvs).cons (a, b)

/-- Greedily pick members for an entry, at most `allow` of them: how many,
and what is left, or `none` inside for a cut. `budget` bounds the number of
picks; each takes a member out, so one more than the map's size is enough. -/
def mapReps (fk fv : CBOR → Option Bool) (cut : Bool) :
    Nat → Option Nat → List (CBOR × CBOR) → Option (Option (Nat × List (CBOR × CBOR)))
  | 0, _, _ => none
  | budget + 1, allow, kvs =>
    if allow = some 0 then some (some (0, kvs)) else do
    match ← mapPick fk fv cut kvs with
    | .none => return some (0, kvs)
    | .cut => return none
    | .found kvs' =>
      return (← mapReps fk fv cut budget (Occ.dec allow) kvs').map fun (n, rest) => (n + 1, rest)

mutual
/-- The outcome of matching `v` against `t`, or `none` when out of fuel. -/
def checkTy (S : Schema) : Nat → Ty → CBOR → Option Bool
  | 0, _, _ => none
  | fuel + 1, t, v =>
    match t with
    | .size t lo hi => do return (← checkTy S fuel t v) && checkPrim lo hi v
    | .cbor base inner seq =>
      match v with
      | .bytes b => do
        if ← checkTy S fuel base (.bytes b) then
          match CBOR.decodeContent seq b with
          | some w => checkTy S fuel inner w
          | none => return false
        else return false
      | _ => some false
    | .ref n args =>
      match S.type? n args with
      | some t => checkTy S fuel t v
      | none => some false
    | .param _ => some false
    | .alt a b => do if ← checkTy S fuel a v then return true else checkTy S fuel b v
    | .array g =>
      match v with
      | .array xs => arrDone <$> arrG S fuel g xs
      | _ => some false
    | .map g =>
      match v with
      | .map kvs => MapOut.done <$> mapG S fuel g kvs
      | _ => some false
    | .tag n t =>
      match v with
      | .tag m w => if n = m then checkTy S fuel t w else some false
      | _ => some false
    | t => some (primMatch t v)

/-- The outcome of matching `g` against the start of `xs`. -/
def arrG (S : Schema) : Nat → Group → List CBOR → Option (Option (List CBOR))
  | 0, _, _ => none
  | fuel + 1, g, xs =>
    match g with
    | .empty => some (some xs)
    | .entry o _ t | .kv o _ t _ => do
      let (k, rest) ← arrReps (checkTy S fuel t) o.hi xs
      return if o.lo ≤ k then some rest else none
    | .seq a b => do
      match ← arrG S fuel a xs with
      | some ys => arrG S fuel b ys
      | none => return none
    | .alt a b => do
      match ← arrG S fuel a xs with
      | some ys => return some ys
      | none => arrG S fuel b xs
    | .ref n args =>
      match S.group? n args with
      | some g => arrG S fuel g xs
      | none => some none

/-- The outcome of matching `g` against the members `kvs` of a map. -/
def mapG (S : Schema) : Nat → Group → List (CBOR × CBOR) → Option MapOut
  | 0, _, _ => none
  | fuel + 1, g, kvs =>
    match g with
    | .empty => some (.ok kvs)
    | .entry o (some l) t =>
      repsOut o <$> mapReps (checkTy S fuel (.textLit l)) (checkTy S fuel t) true
        (kvs.length + 1) o.hi kvs
    | .entry _ none _ => some .fail
    | .kv o k v cut =>
      repsOut o <$> mapReps (checkTy S fuel k) (checkTy S fuel v) cut (kvs.length + 1) o.hi kvs
    | .seq a b => do
      match ← mapG S fuel a kvs with
      | .ok kvs' => mapG S fuel b kvs'
      | r => return r
    | .alt a b => do
      match ← mapG S fuel a kvs with
      | .fail => mapG S fuel b kvs
      | r => return r
    | .ref n args =>
      match S.group? n args with
      | some g => mapG S fuel g kvs
      | none => some .fail
end

/-- Fuel used by `validate`. -/
def defaultFuel : Nat := 256

/-- Whether `v` matches the root of `S`, within `fuel`. -/
def validate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Bool :=
  checkTy S fuel (.ref S.root []) v == some true

end Cwytch
