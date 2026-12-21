import Cwtch.Semantics
import Std.Data.HashMap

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

/-- `arrReps` with the count so far, `k`, so that it takes no stack on long
arrays; compiled code uses it, through `@[csimp]` (ADR 0003). -/
def arrRepsGo (f : CBOR → Option Bool) : Nat → Option Nat → List CBOR → Option (Nat × List CBOR)
  | k, _, [] => some (k, [])
  | k, allow, x :: xs =>
    if allow = some 0 then some (k, x :: xs) else
    match f x with
    | none => none
    | some true => arrRepsGo f (k + 1) (Occ.dec allow) xs
    | some false => some (k, x :: xs)

theorem arrRepsGo_eq (f : CBOR → Option Bool) : ∀ (k : Nat) (allow : Option Nat) (xs : List CBOR),
    arrRepsGo f k allow xs = (arrReps f allow xs).map fun (n, r) => (k + n, r)
  | k, _, [] => by simp [arrRepsGo, arrReps]
  | k, allow, x :: xs => by
    rw [arrRepsGo, arrReps]
    split
    · simp
    rcases f x with _ | _ | _
    · simp
    · simp
    · simp only [arrRepsGo_eq f (k + 1) (Occ.dec allow) xs]
      rcases arrReps f (Occ.dec allow) xs with _ | ⟨n, r⟩
      · rfl
      · simp [Nat.add_assoc, Nat.add_comm 1 n]

/-- `arrReps`, counting from 0 with `arrRepsGo`. -/
def arrRepsFast (f : CBOR → Option Bool) (allow : Option Nat) (xs : List CBOR) :
    Option (Nat × List CBOR) :=
  arrRepsGo f 0 allow xs

@[csimp] theorem arrReps_eq_fast : @arrReps = @arrRepsFast := by
  funext f allow xs
  rw [arrRepsFast, arrRepsGo_eq]
  rcases arrReps f allow xs with _ | ⟨_, _⟩ <;> simp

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

/-! ## Group repetition and rule lookup, fast

Compiled code uses `checkTyFast` in place of `checkTy`, through `@[csimp]`
(ADR 0003). It differs from `checkTy` in two ways:

* Each list of items or members comes with its length. The check that a
  repeated group consumed something (`ys.length < xs.length`) and the budgets
  (`xs.length + 1`) then don't walk the list again, which made each step of a
  repetition linear and the repetition quadratic. What `arrReps` and `mapReps`
  leave is as long as what they were given less what they took.
* Rules are looked up in a hash map, built once for each call, in place of
  `Schema.lookup`'s walk along the list of rules. -/

/-- An outcome of matching a group against an array, with the length of what
is left. -/
def withLen : Option (List CBOR) → Option (List CBOR × Nat) :=
  Option.map fun ys => (ys, ys.length)

/-- An outcome of matching a group against a map, with the number of members
left (0 unless `.ok`). -/
def MapOut.withLen : MapOut → MapOut × Nat
  | .ok kvs => (.ok kvs, kvs.length)
  | r => (r, 0)

/-- `Schema.type?`, with rules looked up by `look`. -/
def typeIn (look : String → Option Rule) (n : String) (args : List Ty) : Option Ty :=
  match look n with
  | some (.type _ t) => some (if args.isEmpty then t else t.subst args)
  | _ => none

/-- `Schema.group?`, with rules looked up by `look`. -/
def groupIn (look : String → Option Rule) (n : String) (args : List Ty) : Option Group :=
  match look n with
  | some (.group _ g) => some (if args.isEmpty then g else g.subst args)
  | _ => none

theorem typeIn_lookup (S : Schema) : typeIn S.lookup = S.type? := rfl
theorem groupIn_lookup (S : Schema) : groupIn S.lookup = S.group? := rfl

/-- The rules of `S` by name; the first of two with the same name wins, as in
`Schema.lookup`. -/
def Schema.index (S : Schema) : Std.HashMap String Rule :=
  S.rules.foldr (fun p m => m.insert p.1 p.2) ∅

theorem Schema.index_get (S : Schema) (n : String) : S.index[n]? = S.lookup n := by
  unfold Schema.index Schema.lookup
  induction S.rules with
  | nil => simp
  | cons p rules ih =>
    obtain ⟨k, r⟩ := p
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.lookup]
    by_cases h : n = k
    · subst h; simp
    · have hb : (n == k) = false := by simpa using h
      simp [hb, Ne.symm h]

/-- `arrReps` leaves the items it doesn't take. -/
theorem arrReps_length {f : CBOR → Option Bool} :
    ∀ {allow xs k rest}, arrReps f allow xs = some (k, rest) → rest.length + k = xs.length
  | _, [], k, rest, h => by simp [arrReps] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | allow, x :: xs, k, rest, h => by
    simp only [arrReps] at h
    split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp
    · obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · obtain ⟨⟨k', r'⟩, hr, h⟩ := Option.bind_eq_some_iff.1 h
        simp at h; obtain ⟨rfl, rfl⟩ := h
        have := arrReps_length hr; simp; omega
      · simp at h; obtain ⟨rfl, rfl⟩ := h; simp

/-- A pick takes out exactly one member. -/
theorem mapPick_found_length {fk fv : CBOR → Option Bool} {cut : Bool} :
    ∀ {kvs kvs'}, mapPick fk fv cut kvs = some (.found kvs') → kvs'.length + 1 = kvs.length := by
  intro kvs
  induction kvs with
  | nil => intro kvs' h; simp [mapPick] at h
  | cons p kvs ih =>
    obtain ⟨a, b⟩ := p
    intro kvs' h
    -- Passing over the first member keeps it in what is left.
    have rest (h : (mapPick fk fv cut kvs >>= fun r => pure (r.cons (a, b))) = some (.found kvs')) :
        kvs'.length + 1 = ((a, b) :: kvs).length := by
      obtain ⟨r, hr, hc⟩ := Option.bind_eq_some_iff.1 h
      cases r <;> simp [PickOut.cons] at hc; subst hc; simp [ih hr]
    simp only [mapPick] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · simp at h; subst h; simp
      · split at h
        · simp at h
        · exact rest h
    · exact rest h

/-- `mapReps` leaves the members it doesn't take. -/
theorem mapReps_length {fk fv : CBOR → Option Bool} {cut : Bool} :
    ∀ {budget allow kvs k rest}, mapReps fk fv cut budget allow kvs = some (some (k, rest)) →
      rest.length + k = kvs.length
  | 0, _, _, _, _, h => by simp [mapReps] at h
  | budget + 1, allow, kvs, k, rest, h => by
    simp only [mapReps] at h
    split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; simp
      · simp at h
      · rename_i kvs' 
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
        cases o with
        | none => simp at h
        | some o =>
          obtain ⟨k', r'⟩ := o
          simp at h; obtain ⟨rfl, rfl⟩ := h
          have h1 := mapReps_length ho
          have h2 := mapPick_found_length hp
          omega

/-- `arrGReps` on items `xs` of length `n`, with `f` given and giving lengths. -/
def arrGRepsN (f : List CBOR → Nat → Option (Option (List CBOR × Nat))) :
    Nat → Nat → Option Nat → List CBOR → Nat → Option (Option (List CBOR × Nat))
  | 0, _, _, _, _ => none
  | budget + 1, lo, allow, xs, n =>
    if allow = some 0 then some (if lo = 0 then some (xs, n) else none) else do
    match ← f xs n with
    | none => return (if lo = 0 then some (xs, n) else none)
    | some (ys, m) =>
      if m < n then arrGRepsN f budget (lo - 1) (Occ.dec allow) ys m
      else return some (xs, n)

theorem arrGRepsN_eq {f : List CBOR → Option (Option (List CBOR))}
    {f' : List CBOR → Nat → Option (Option (List CBOR × Nat))}
    (hf : ∀ xs, f' xs xs.length = withLen <$> f xs) :
    ∀ budget lo allow xs,
      arrGRepsN f' budget lo allow xs xs.length = withLen <$> arrGReps f budget lo allow xs
  | 0, _, _, _ => by simp [arrGRepsN, arrGReps]
  | budget + 1, lo, allow, xs => by
    simp only [arrGRepsN, arrGReps]
    split
    · split <;> simp [withLen]
    · rw [hf]
      cases f xs with
      | none => simp
      | some r =>
        cases r with
        | none => split <;> simp [withLen]
        | some ys =>
          simp only [withLen, Option.map_some, Option.bind_eq_bind, Option.bind_some,
            Option.map_eq_map]
          split
          · exact arrGRepsN_eq hf budget _ _ ys
          · simp

/-- `mapGReps` on members `kvs` of length `n`, with `f` given and giving
lengths. -/
def mapGRepsN (f : List (CBOR × CBOR) → Nat → Option (MapOut × Nat)) :
    Nat → Nat → Option Nat → List (CBOR × CBOR) → Nat → Option (MapOut × Nat)
  | 0, _, _, _, _ => none
  | budget + 1, lo, allow, kvs, n =>
    if allow = some 0 then some (if lo = 0 then (.ok kvs, n) else (.fail, 0)) else do
    match ← f kvs n with
    | (.fail, _) => return (if lo = 0 then (.ok kvs, n) else (.fail, 0))
    | (.cut, _) => return (.cut, 0)
    | (.ok kvs', m) =>
      if m < n then mapGRepsN f budget (lo - 1) (Occ.dec allow) kvs' m
      else return (.ok kvs, n)

theorem mapGRepsN_eq {f : List (CBOR × CBOR) → Option MapOut}
    {f' : List (CBOR × CBOR) → Nat → Option (MapOut × Nat)}
    (hf : ∀ kvs, f' kvs kvs.length = MapOut.withLen <$> f kvs) :
    ∀ budget lo allow kvs,
      mapGRepsN f' budget lo allow kvs kvs.length = MapOut.withLen <$> mapGReps f budget lo allow kvs
  | 0, _, _, _ => by simp [mapGRepsN, mapGReps]
  | budget + 1, lo, allow, kvs => by
    simp only [mapGRepsN, mapGReps]
    split
    · split <;> simp [MapOut.withLen]
    · rw [hf]
      cases f kvs with
      | none => simp
      | some r =>
        cases r with
        | fail => split <;> simp [MapOut.withLen]
        | cut => simp [MapOut.withLen]
        | ok kvs' =>
          simp only [MapOut.withLen, Option.map_eq_map, Option.map_some, Option.bind_eq_bind,
            Option.bind_some]
          split
          · exact mapGRepsN_eq hf budget _ _ kvs'
          · simp [MapOut.withLen]

/-- `repsOut`, with the number of members left, given `n` before. -/
def repsOutN (o : Occ) (n : Nat) : Option (Nat × List (CBOR × CBOR)) → MapOut × Nat
  | none => (.cut, 0)
  | some (k, rest) => if o.lo ≤ k then (.ok rest, n - k) else (.fail, 0)

mutual
/-- `checkTy`, with rules looked up by `look`. -/
def checkTyN (look : String → Option Rule) : Nat → Ty → CBOR → Option Bool
  | 0, _, _ => none
  | fuel + 1, t, v =>
    match t with
    | .cborOf inner seq =>
      match v with
      | .bytes b =>
        match CBOR.decodeContent seq b with
        | some w => if w.distinct then checkTyN look fuel inner w else some false
        | none => some false
      | _ => some false
    | .ref n args =>
      match typeIn look n args with
      | some t => checkTyN look fuel t v
      | none => some false
    | .param _ => some false
    | .alt a b => do if ← checkTyN look fuel a v then return true else checkTyN look fuel b v
    | .array g =>
      match v with
      | .array xs => (fun r => arrDone (r.map Prod.fst)) <$> arrGN look fuel g xs xs.length
      | _ => some false
    | .map g =>
      match v with
      | .map kvs => (fun r => r.1.done) <$> mapGN look fuel g kvs kvs.length
      | _ => some false
    | .tagIn num t =>
      match v with
      | .tag m w => if primMatch num (.uint m) then checkTyN look fuel t w else some false
      | _ => some false
    | .and a b => do if ← checkTyN look fuel a v then checkTyN look fuel b v else return false
    | .bitsOf ctl =>
      match setBits v with
      | some ns => allBits (checkTyN look fuel ctl) ns
      | none => some false
    | t => some (primMatch t v)

/-- `arrG` on items `xs` of length `n`, giving the length of what is left. -/
def arrGN (look : String → Option Rule) :
    Nat → Group → List CBOR → Nat → Option (Option (List CBOR × Nat))
  | 0, _, _, _ => none
  | fuel + 1, g, xs, n =>
    match g with
    | .empty => some (some (xs, n))
    | .entry o t | .kv o _ t _ => do
      let (k, rest) ← arrReps (checkTyN look fuel t) o.hi xs
      return if o.lo ≤ k then some (rest, n - k) else none
    | .seq a b => do
      match ← arrGN look fuel a xs n with
      | some (ys, m) => arrGN look fuel b ys m
      | none => return none
    | .alt a b => do
      match ← arrGN look fuel a xs n with
      | some r => return some r
      | none => arrGN look fuel b xs n
    | .ref name args =>
      match groupIn look name args with
      | some g => arrGN look fuel g xs n
      | none => some none
    | .rep o g => arrGRepsN (arrGN look fuel g) (n + 1) o.lo o.hi xs n

/-- `mapG` on members `kvs` of length `n`, giving the number left. -/
def mapGN (look : String → Option Rule) :
    Nat → Group → List (CBOR × CBOR) → Nat → Option (MapOut × Nat)
  | 0, _, _, _ => none
  | fuel + 1, g, kvs, n =>
    match g with
    | .empty => some (.ok kvs, n)
    | .entry _ _ => some (.fail, 0)
    | .kv o k v cut =>
      repsOutN o n <$> mapReps (checkTyN look fuel k) (checkTyN look fuel v) cut (n + 1) o.hi kvs
    | .seq a b => do
      match ← mapGN look fuel a kvs n with
      | (.ok kvs', m) => mapGN look fuel b kvs' m
      | r => return r
    | .alt a b => do
      match ← mapGN look fuel a kvs n with
      | (.fail, _) => mapGN look fuel b kvs n
      | r => return r
    | .ref name args =>
      match groupIn look name args with
      | some g => mapGN look fuel g kvs n
      | none => some (.fail, 0)
    | .rep o g => mapGRepsN (mapGN look fuel g) (n + 1) o.lo o.hi kvs n
end

theorem arrDone_withLen : (fun r => arrDone (Option.map Prod.fst r)) ∘ withLen = arrDone := by
  funext r; cases r <;> rfl

theorem done_withLen : (fun r => r.1.done) ∘ MapOut.withLen = MapOut.done := by
  funext r; cases r <;> rfl

/-- The fast definitions compute the reference ones. -/
theorem checkTyN_eq (S : Schema) : ∀ fuel,
    checkTyN S.lookup fuel = checkTy S fuel ∧
    (∀ g xs, arrGN S.lookup fuel g xs xs.length = withLen <$> arrG S fuel g xs) ∧
    (∀ g kvs, mapGN S.lookup fuel g kvs kvs.length = MapOut.withLen <$> mapG S fuel g kvs)
  | 0 => ⟨by funext t v; simp [checkTyN, checkTy], by simp [arrGN, arrG],
      by simp [mapGN, mapG]⟩
  | fuel + 1 => by
    obtain ⟨hT, hA, hM⟩ := checkTyN_eq S fuel
    refine ⟨?_, ?_, ?_⟩
    · funext t v
      cases t <;> simp [checkTyN, checkTy, hT, hA, hM, typeIn_lookup, arrDone_withLen, done_withLen]
    · intro g xs
      cases g with
      | empty => simp [arrGN, arrG, withLen]
      | entry o t | kv o _ t _ =>
        simp only [arrGN, arrG, hT]
        rcases h : arrReps (checkTy S fuel t) o.hi xs with _ | ⟨k, rest⟩
        · rfl
        · have := arrReps_length h
          simp only [Option.bind_eq_bind, Option.bind_some, Functor.map]
          split <;> simp [withLen]; omega
      | seq a b =>
        simp only [arrGN, arrG, hA]
        cases arrG S fuel a xs with
        | none => rfl
        | some r => cases r <;> simp [withLen, hA]
      | alt a b =>
        simp only [arrGN, arrG, hA]
        cases arrG S fuel a xs with
        | none => rfl
        | some r => cases r <;> simp [withLen]
      | ref name args =>
        simp only [arrGN, arrG, groupIn_lookup]
        cases S.group? name args <;> simp [withLen, hA]
      | rep o g => exact arrGRepsN_eq (hA g) _ _ _ _
    · intro g kvs
      cases g with
      | empty => simp [mapGN, mapG, MapOut.withLen]
      | entry => simp [mapGN, mapG, MapOut.withLen]
      | kv o k v cut =>
        simp only [mapGN, mapG, hT]
        rcases h : mapReps (checkTy S fuel k) (checkTy S fuel v) cut (kvs.length + 1) o.hi kvs
          with _ | _ | ⟨n, rest⟩
        · rfl
        · rfl
        · have := mapReps_length h
          simp only [Functor.map, Option.map_some, repsOutN, repsOut]
          split <;> simp [MapOut.withLen]; omega
      | seq a b =>
        simp only [mapGN, mapG, hM]
        cases mapG S fuel a kvs with
        | none => rfl
        | some r => cases r <;> simp [MapOut.withLen, hM]
      | alt a b =>
        simp only [mapGN, mapG, hM]
        cases mapG S fuel a kvs with
        | none => rfl
        | some r => cases r <;> simp [MapOut.withLen]
      | ref name args =>
        simp only [mapGN, mapG, groupIn_lookup]
        cases S.group? name args <;> simp [MapOut.withLen, hM]
      | rep o g => exact mapGRepsN_eq (hM g) _ _ _ _

/-- `checkTy`, with a hash map of the rules. -/
def checkTyFast (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) : Option Bool :=
  let index := S.index
  checkTyN (fun n => index[n]?) fuel t v

@[csimp] theorem checkTy_eq_fast : @checkTy = @checkTyFast := by
  funext S fuel t v
  have : (fun n => S.index[n]?) = S.lookup := funext (Schema.index_get S)
  simp only [checkTyFast, this, (checkTyN_eq S fuel).1]


/-- Fuel used by `validate`: 2^20. Each nested check costs one, so fuel bounds
how deep checks nest, not how many there are. Cardano's `plutus_data` nested as
deep as the decoder allows, through its 129-way `constr` choice, needs about
67,000. A schema that refers to itself without consuming data runs out in a
few tens of milliseconds; fuel is monotone, so more never changes a verdict.
The total work is not bounded by fuel: ordered choices can repeat checks
(ADR 0012). -/
def defaultFuel : Nat := 2 ^ 20

/-- The outcome for `v` as a whole, within `fuel`: `false` if a map in it has
a key twice (ADR 0011), otherwise whether it matches the root of `S`. -/
def checkRoot (S : Schema) (fuel : Nat) (v : CBOR) : Option Bool :=
  if v.distinct then checkTy S fuel (.ref S.root []) v else some false

/-- Whether `v` is valid for `S`, within `fuel`. -/
def validate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Bool :=
  checkRoot S fuel v == some true

end Cwtch
