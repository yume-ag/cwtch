import Cwtch.Semantics

/-!
# An executable validator

Computes the outcomes of `Cwtch.Semantics`: PEG matching, with greedy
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

namespace Cwtch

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

/-- A group repeated greedily over the start of an array, needing `lo` more, at
most `allow` times; `f` matches the group once. A match that consumes nothing
ends the repetition (and meets `lo`: it would match again the same way).
`budget` bounds the steps: each consumes an item, so one more than the
array's length is enough. -/
def arrGReps (f : List CBOR → Option (Option (List CBOR))) :
    Nat → Nat → Option Nat → List CBOR → Option (Option (List CBOR))
  | 0, _, _, _ => none
  | budget + 1, lo, allow, xs =>
    if allow = some 0 then some (if lo = 0 then some xs else none) else do
    match ← f xs with
    | none => return (if lo = 0 then some xs else none)
    | some ys =>
      if ys.length < xs.length then arrGReps f budget (lo - 1) (Occ.dec allow) ys
      else return some xs

/-- As `arrGReps`, for the members of a map. -/
def mapGReps (f : List (CBOR × CBOR) → Option MapOut) :
    Nat → Nat → Option Nat → List (CBOR × CBOR) → Option MapOut
  | 0, _, _, _ => none
  | budget + 1, lo, allow, kvs =>
    if allow = some 0 then some (if lo = 0 then .ok kvs else .fail) else do
    match ← f kvs with
    | .fail => return (if lo = 0 then .ok kvs else .fail)
    | .cut => return .cut
    | .ok kvs' =>
      if kvs'.length < kvs.length then mapGReps f budget (lo - 1) (Occ.dec allow) kvs'
      else return .ok kvs

/-! ## Repeated map entries in one pass

`mapReps` picks one member at a time, and each pick looks again at the members
earlier picks passed over. They are passed over again (the checks give the
same answers), so a single walk through the map, keeping the members passed
over, gives the same outcome in linear time. Compiled code uses it, through
`@[csimp]`, which requires the proof that the two are equal (ADR 0003). -/

/-- `mapReps` in one walk: `n` members taken so far, `skipped` the members
passed over (in reverse), `rest` those not looked at yet. -/
def mapRepsGo (fk fv : CBOR → Option Bool) (cut : Bool) :
    Nat → Option Nat → Nat → List (CBOR × CBOR) → List (CBOR × CBOR) →
      Option (Option (Nat × List (CBOR × CBOR)))
  | 0, _, _, _, _ => none
  | budget + 1, allow, n, skipped, rest =>
    if allow = some 0 then some (some (n, skipped.reverse ++ rest)) else
    match rest with
    | [] => some (some (n, skipped.reverse))
    | (a, b) :: rest' => do
      if ← fk a then
        if ← fv b then mapRepsGo fk fv cut budget (Occ.dec allow) (n + 1) skipped rest'
        else if cut then some none
        else mapRepsGo fk fv cut (budget + 1) allow n ((a, b) :: skipped) rest'
      else mapRepsGo fk fv cut (budget + 1) allow n ((a, b) :: skipped) rest'

def mapRepsFast (fk fv : CBOR → Option Bool) (cut : Bool) (budget : Nat) (allow : Option Nat)
    (kvs : List (CBOR × CBOR)) : Option (Option (Nat × List (CBOR × CBOR))) :=
  mapRepsGo fk fv cut budget allow 0 [] kvs

/-- Put back members that were passed over, in order. -/
def PickOut.consAll : List (CBOR × CBOR) → PickOut → PickOut
  | [], r => r
  | p :: pre, r => (consAll pre r).cons p

@[simp] theorem PickOut.consAll_none : ∀ pre, PickOut.consAll pre .none = .none
  | [] => rfl
  | _ :: pre => by simp [consAll, consAll_none pre, cons]

@[simp] theorem PickOut.consAll_cut : ∀ pre, PickOut.consAll pre .cut = .cut
  | [] => rfl
  | _ :: pre => by simp [consAll, consAll_cut pre, cons]

@[simp] theorem PickOut.consAll_found (rest : List (CBOR × CBOR)) :
    ∀ pre, PickOut.consAll pre (.found rest) = .found (pre ++ rest)
  | [] => rfl
  | _ :: pre => by simp [consAll, consAll_found rest pre, cons]

/-- A member that a pick passes over. -/
def Skips (fk fv : CBOR → Option Bool) (cut : Bool) (p : CBOR × CBOR) : Prop :=
  fk p.1 = some false ∨ (fk p.1 = some true ∧ fv p.2 = some false ∧ cut = false)

/-- A pick passes over members it passed over before. -/
theorem mapPick_skips {fk fv : CBOR → Option Bool} {cut : Bool} {rest : List (CBOR × CBOR)} :
    ∀ pre : List (CBOR × CBOR), (∀ p ∈ pre, Skips fk fv cut p) →
      mapPick fk fv cut (pre ++ rest) = (mapPick fk fv cut rest).map (PickOut.consAll pre)
  | [], _ => by simp [PickOut.consAll]
  | (a, b) :: pre, h => by
    have hpre := mapPick_skips (rest := rest) pre (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hab := h (a, b) (by simp)
    simp only [List.cons_append, mapPick, Option.bind_eq_bind, hpre]
    rcases hab with hk | ⟨hk, hv, hc⟩
    · simp only at hk
      cases mapPick fk fv cut rest <;> simp [hk, PickOut.consAll]
    · simp only at hk hv; subst hc
      cases mapPick fk fv false rest <;> simp [hk, hv, PickOut.consAll]

/-- The walk computes `mapReps` on the members passed over and those left,
with the count shifted by those already taken. -/
theorem mapRepsGo_eq {fk fv : CBOR → Option Bool} {cut : Bool} :
    ∀ (rest : List (CBOR × CBOR)) (budget : Nat) (allow : Option Nat) (n : Nat)
      (skipped : List (CBOR × CBOR)), (∀ p ∈ skipped, Skips fk fv cut p) →
      mapRepsGo fk fv cut budget allow n skipped rest =
        (mapReps fk fv cut budget allow (skipped.reverse ++ rest)).map
          (Option.map fun (k, r) => (k + n, r)) := by
  intro rest
  induction rest with
  | nil =>
    intro budget allow n skipped hs
    cases budget with
    | zero => simp [mapRepsGo, mapReps]
    | succ budget =>
      by_cases ha : allow = some 0
      · simp [mapRepsGo, mapReps, ha]
      · have hp := mapPick_skips (rest := []) (fk := fk) (fv := fv) (cut := cut) skipped.reverse
          (fun p hp => hs p (List.mem_reverse.mp hp))
        simp only [List.append_nil] at hp
        simp [mapRepsGo, mapReps, ha, hp, mapPick]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    intro budget allow n skipped hs
    cases budget with
    | zero => simp [mapRepsGo, mapReps]
    | succ budget =>
      by_cases ha : allow = some 0
      · simp [mapRepsGo, mapReps, ha]
      · have hp := mapPick_skips (rest := (a, b) :: rest) (fk := fk) (fv := fv) (cut := cut)
          skipped.reverse (fun p hp => hs p (List.mem_reverse.mp hp))
        have hp' := mapPick_skips (rest := rest) (fk := fk) (fv := fv) (cut := cut)
          skipped.reverse (fun p hp => hs p (List.mem_reverse.mp hp))
        -- Passing over `(a, b)` keeps the list the same, with `(a, b)` moved to `skipped`.
        have hskip : Skips fk fv cut (a, b) →
            mapRepsGo fk fv cut (budget + 1) allow n ((a, b) :: skipped) rest =
              (mapReps fk fv cut (budget + 1) allow (skipped.reverse ++ (a, b) :: rest)).map
                (Option.map fun (k, r) => (k + n, r)) := by
          intro hab
          rw [ih (budget + 1) allow n ((a, b) :: skipped) (by
            intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · exact hab
            · exact hs q hq)]
          simp
        simp only [mapRepsGo, ha, ite_false, Option.bind_eq_bind]
        cases hka : fk a with
        | none => simp [mapReps, ha, hp, mapPick, hka]
        | some kb =>
          cases kb with
          | false => simpa using hskip (Or.inl hka)
          | true =>
            simp only [Option.bind_some, ite_true]
            cases hvb : fv b with
            | none => simp [mapReps, ha, hp, mapPick, hka, hvb]
            | some vb =>
              cases vb with
              | true =>
                simp only [Option.bind_some, ite_true]
                rw [ih budget (Occ.dec allow) (n + 1) skipped hs]
                simp [mapReps, ha, hp, mapPick, hka, hvb]
                cases mapReps fk fv cut budget (Occ.dec allow) (skipped.reverse ++ rest) with
                | none => rfl
                | some o => cases o <;> simp [Nat.add_assoc, Nat.add_comm 1]
              | false =>
                cases cut with
                | true =>
                  simp [mapReps, ha, hp, mapPick, hka, hvb]
                | false => simpa using hskip (Or.inr ⟨hka, hvb, rfl⟩)

@[csimp] theorem mapReps_eq_fast : @mapReps = @mapRepsFast := by
  funext fk fv cut budget allow kvs
  simp [mapRepsFast, mapRepsGo_eq kvs budget allow 0 [] (by simp)]

/-- Whether each of the bit numbers `ns` satisfies `f`, for `.bits`. -/
def allBits (f : CBOR → Option Bool) : List Nat → Option Bool
  | [] => some true
  | n :: ns => do if ← f (.uint n) then allBits f ns else return false

mutual
/-- The outcome of matching `v` against `t`, or `none` when out of fuel. -/
def checkTy (S : Schema) : Nat → Ty → CBOR → Option Bool
  | 0, _, _ => none
  | fuel + 1, t, v =>
    match t with
    | .cborOf inner seq =>
      match v with
      | .bytes b =>
        match CBOR.decodeContent seq b with
        | some w => if w.distinct then checkTy S fuel inner w else some false
        | none => some false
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
    | .tagIn num t =>
      match v with
      | .tag m w => if primMatch num (.uint m) then checkTy S fuel t w else some false
      | _ => some false
    | .and a b => do if ← checkTy S fuel a v then checkTy S fuel b v else return false
    | .bitsOf ctl =>
      match setBits v with
      | some ns => allBits (checkTy S fuel ctl) ns
      | none => some false
    | t => some (primMatch t v)

/-- The outcome of matching `g` against the start of `xs`. -/
def arrG (S : Schema) : Nat → Group → List CBOR → Option (Option (List CBOR))
  | 0, _, _ => none
  | fuel + 1, g, xs =>
    match g with
    | .empty => some (some xs)
    | .entry o t | .kv o _ t _ => do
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
    | .rep o g => arrGReps (arrG S fuel g) (xs.length + 1) o.lo o.hi xs

/-- The outcome of matching `g` against the members `kvs` of a map. -/
def mapG (S : Schema) : Nat → Group → List (CBOR × CBOR) → Option MapOut
  | 0, _, _ => none
  | fuel + 1, g, kvs =>
    match g with
    | .empty => some (.ok kvs)
    | .entry _ _ => some .fail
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
    | .rep o g => mapGReps (mapG S fuel g) (kvs.length + 1) o.lo o.hi kvs
end

/-- Fuel used by `validate`: 2^20. Each node of the schema matched costs one, so
Cardano's `plutus_data` nested as deep as the decoder allows, through its
129-way `constr` choice, needs about 67,000. A schema that refers to itself
without consuming data runs out in a few tens of milliseconds; fuel is
monotone, so more never changes a verdict. -/
def defaultFuel : Nat := 2 ^ 20

/-- The outcome for `v` as a whole, within `fuel`: `false` if a map in it has
a key twice (ADR 0011), otherwise whether it matches the root of `S`. -/
def checkRoot (S : Schema) (fuel : Nat) (v : CBOR) : Option Bool :=
  if v.distinct then checkTy S fuel (.ref S.root []) v else some false

/-- Whether `v` is valid for `S`, within `fuel`. -/
def validate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Bool :=
  checkRoot S fuel v == some true

end Cwtch
