import Cwtch.Validator

/-!
# The validator is sound

Every outcome the validator computes is the one the semantics gives:
`sound` turns `checkTy S fuel t v = some b` into a derivation of
`Matches S t v b`, and likewise for groups. In particular
`validate S v fuel = true → Valid S v`, for any fuel.

These are programs: each recurses structurally (on a list, a budget or the
fuel), so the compiler can run them, and `derive` uses them to explain what
the validator did.
-/

namespace Cwtch

def arrReps_sound {S : Schema} {t : Ty} {f : CBOR → Option Bool}
    (hf : ∀ x b, f x = some b → Matches S t x b) :
    ∀ {xs allow k r}, arrReps f allow xs = some (k, r) → ArrReps S t allow xs k r := by
  intro xs
  match xs with
  | [] =>
    intro allow k r h
    simp [arrReps] at h; obtain ⟨rfl, rfl⟩ := h
    by_cases hne : allow = some 0
    · subst hne; exact .full
    · exact .nil hne
  | x :: xs =>
    have ih : ∀ {allow k r}, arrReps f allow xs = some (k, r) → ArrReps S t allow xs k r :=
      fun h => arrReps_sound hf h
    intro allow k r h
    by_cases hne : allow = some 0
    · subst hne; simp [arrReps] at h; obtain ⟨rfl, rfl⟩ := h; exact .full
    · simp only [arrReps, hne, ite_false, Option.bind_eq_bind] at h
      cases hx : f x with
      | none => simp [hx] at h
      | some b =>
        cases b with
        | false =>
          simp [hx] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .stop hne (hf _ _ hx)
        | true =>
          simp only [hx, Option.bind_some, ite_true] at h
          -- What the rest gave follows from `h`: evaluating it again would make
          -- a derivation quadratic in the length of the array.
          have hr : arrReps f (Occ.dec allow) xs = some (k - 1, r) ∧ k = k - 1 + 1 := by
            cases hr : arrReps f (Occ.dec allow) xs with
            | none => simp [hr] at h
            | some p => obtain ⟨k', r'⟩ := p; simp [hr] at h; obtain ⟨rfl, rfl⟩ := h; simp
          rw [hr.2]
          exact .step hne (hf _ _ hx) (ih hr.1)

/-- A member passed over, taken back off. -/
def PickOut.uncons : PickOut → PickOut
  | .found (_ :: rest) => .found rest
  | r => r

/-- What picking from the rest of the members gave, from what picking from all
of them gave, after passing over the first: with no need to pick again. -/
theorem mapPick_rest {fk fv : CBOR → Option Bool} {cut : Bool} {kvs : List (CBOR × CBOR)}
    {p : CBOR × CBOR} {r : PickOut}
    (h : (mapPick fk fv cut kvs >>= fun r' => some (r'.cons p)) = some r) :
    mapPick fk fv cut kvs = some r.uncons ∧ r = r.uncons.cons p := by
  cases hr : mapPick fk fv cut kvs with
  | none => simp [hr] at h
  | some r' =>
    simp [hr] at h; subst h
    cases r' <;> simp [PickOut.cons, PickOut.uncons]

def mapPick_sound {S : Schema} {k v : Ty} {fk fv : CBOR → Option Bool} {cut : Bool}
    (hk : ∀ a b, fk a = some b → Matches S k a b) (hv : ∀ a b, fv a = some b → Matches S v a b) :
    ∀ {kvs r}, mapPick fk fv cut kvs = some r → MapPick S k v cut kvs r := by
  intro kvs
  match kvs with
  | [] => intro r h; simp [mapPick] at h; subst h; exact .nil
  | (a, b) :: kvs =>
    have ih : ∀ {r}, mapPick fk fv cut kvs = some r → MapPick S k v cut kvs r :=
      fun h => mapPick_sound hk hv h
    intro r h
    simp only [mapPick] at h
    cases hka : fk a with
    | none => simp [hka] at h
    | some kb =>
      cases kb with
      | false =>
        simp only [hka, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false] at h
        have hr := mapPick_rest h
        rw [hr.2]
        exact .skipKey (hk _ _ hka) (ih hr.1)
      | true =>
        simp only [hka, Option.bind_eq_bind, Option.bind_some, ite_true] at h
        cases hvb : fv b with
        | none => simp [hvb] at h
        | some vb =>
          cases vb with
          | true => simp [hvb] at h; subst h; exact .hit (hk _ _ hka) (hv _ _ hvb)
          | false =>
            cases cut with
            | true => simp [hvb] at h; subst h; exact .cut (hk _ _ hka) (hv _ _ hvb)
            | false =>
              simp only [hvb, Option.bind_some, Bool.false_eq_true, ite_false] at h
              have hr := mapPick_rest h
              rw [hr.2]
              exact .skipValue (hk _ _ hka) (hv _ _ hvb) (ih hr.1)

def mapReps_sound {S : Schema} {k v : Ty} {fk fv : CBOR → Option Bool} {cut : Bool}
    (hk : ∀ a b, fk a = some b → Matches S k a b) (hv : ∀ a b, fv a = some b → Matches S v a b) :
    ∀ {budget allow kvs r}, mapReps fk fv cut budget allow kvs = some r → MapReps S k v cut allow kvs r := by
  intro budget
  match budget with
  | 0 => intro allow kvs r h; simp [mapReps] at h
  | budget + 1 =>
    have ih : ∀ {allow kvs r}, mapReps fk fv cut budget allow kvs = some r →
        MapReps S k v cut allow kvs r := fun h => mapReps_sound hk hv h
    intro allow kvs r h
    by_cases hne : allow = some 0
    · subst hne; simp [mapReps] at h; subst h; exact .full
    · simp only [mapReps, hne, ite_false] at h
      have h' := h
      cases hp : mapPick fk fv cut kvs with
      | none => simp [hp] at h'
      | some p =>
        have hpick := mapPick_sound hk hv hp
        cases p with
        | none => simp [hp] at h'; subst h'; exact .stop hne hpick
        | cut => simp [hp] at h'; subst h'; exact .cut hne hpick
        | found kvs' =>
          simp only [hp, Option.bind_eq_bind, Option.bind_some] at h'
          -- As for `arrReps_sound`: what the rest gave follows from `h'`.
          let pred : Option (Nat × List (CBOR × CBOR)) → Option (Nat × List (CBOR × CBOR)) :=
            Option.map fun (n, rest) => (n - 1, rest)
          have hr : mapReps fk fv cut budget (Occ.dec allow) kvs' = some (pred r) ∧
              r = (pred r).map fun (n, rest) => (n + 1, rest) := by
            cases hr : mapReps fk fv cut budget (Occ.dec allow) kvs' with
            | none => simp [hr] at h'
            | some r' =>
              simp [hr] at h'; subst h'
              cases r' <;> simp [pred]
          rw [hr.2]
          exact .step hne hpick (ih hr.1)

def allBits_sound {S : Schema} {ctl : Ty} {f : CBOR → Option Bool}
    (hf : ∀ x b, f x = some b → Matches S ctl x b) :
    ∀ {ns r}, allBits f ns = some r → BitsOk S ctl ns r := by
  intro ns
  match ns with
  | [] => intro r h; simp [allBits] at h; subst h; exact .nil
  | n :: ns =>
    have ih : ∀ {r}, allBits f ns = some r → BitsOk S ctl ns r := fun h => allBits_sound hf h
    intro r h
    simp only [allBits, Option.bind_eq_bind] at h
    cases hn : f (.uint n) with
    | none => simp [hn] at h
    | some b =>
      cases b with
      | true => simp only [hn, Option.bind_some, ite_true] at h; exact .ok (hf _ _ hn) (ih h)
      | false => simp [hn] at h; subst h; exact .bad (hf _ _ hn)

def arrGReps_sound {S : Schema} {g : Group} {f : List CBOR → Option (Option (List CBOR))}
    (hf : ∀ xs r, f xs = some r → ArrMatch S g xs r) :
    ∀ {budget lo allow xs r}, arrGReps f budget lo allow xs = some r → ArrGReps S g lo allow xs r := by
  intro budget
  match budget with
  | 0 => intro lo allow xs r h; simp [arrGReps] at h
  | budget + 1 =>
    have ih : ∀ {lo allow xs r}, arrGReps f budget lo allow xs = some r →
        ArrGReps S g lo allow xs r := fun h => arrGReps_sound hf h
    intro lo allow xs r h
    by_cases hne : allow = some 0
    · subst hne; simp [arrGReps] at h; subst h; exact .full
    · simp only [arrGReps, hne, ite_false, Option.bind_eq_bind] at h
      cases hx : f xs with
      | none => simp [hx] at h
      | some o =>
        cases o with
        | none => simp [hx] at h; subst h; exact .stop hne (hf _ _ hx)
        | some ys =>
          simp only [hx, Option.bind_some] at h
          by_cases hl : ys.length < xs.length
          · simp only [hl, ite_true] at h; exact .step hne (hf _ _ hx) hl (ih h)
          · simp [hl] at h; subst h; exact .empty hne (hf _ _ hx) (by omega)

def mapGReps_sound {S : Schema} {g : Group} {f : List (CBOR × CBOR) → Option MapOut}
    (hf : ∀ kvs r, f kvs = some r → MapMatch S g kvs r) :
    ∀ {budget lo allow kvs r}, mapGReps f budget lo allow kvs = some r → MapGReps S g lo allow kvs r := by
  intro budget
  match budget with
  | 0 => intro lo allow kvs r h; simp [mapGReps] at h
  | budget + 1 =>
    have ih : ∀ {lo allow kvs r}, mapGReps f budget lo allow kvs = some r →
        MapGReps S g lo allow kvs r := fun h => mapGReps_sound hf h
    intro lo allow kvs r h
    by_cases hne : allow = some 0
    · subst hne; simp [mapGReps] at h; subst h; exact .full
    · simp only [mapGReps, hne, ite_false, Option.bind_eq_bind] at h
      cases hx : f kvs with
      | none => simp [hx] at h
      | some o =>
        cases o with
        | fail => simp [hx] at h; subst h; exact .stop hne (hf _ _ hx)
        | cut => simp [hx] at h; subst h; exact .cut hne (hf _ _ hx)
        | ok kvs' =>
          simp only [hx, Option.bind_some] at h
          by_cases hl : kvs'.length < kvs.length
          · simp only [hl, ite_true] at h; exact .step hne (hf _ _ hx) hl (ih h)
          · simp [hl] at h; subst h; exact .empty hne (hf _ _ hx) (by omega)

def sound (S : Schema) : ∀ fuel,
    (∀ t v b, checkTy S fuel t v = some b → Matches S t v b) ×
    (∀ g xs r, arrG S fuel g xs = some r → ArrMatch S g xs r) ×
    (∀ g kvs r, mapG S fuel g kvs = some r → MapMatch S g kvs r) := by
  intro fuel
  match fuel with
  | 0 =>
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;>
      simp [checkTy, arrG, mapG] at h
  | fuel + 1 =>
    -- Eta-expanded, so that running this doesn't build `sound S fuel` (and so
    -- every smaller fuel) before it is needed: building a derivation then
    -- costs time in proportion to the data, not to the fuel.
    have ihT : ∀ t v b, checkTy S fuel t v = some b → Matches S t v b :=
      fun t v b h => (sound S fuel).1 t v b h
    have ihA : ∀ g xs r, arrG S fuel g xs = some r → ArrMatch S g xs r :=
      fun g xs r h => (sound S fuel).2.1 g xs r h
    have ihM : ∀ g kvs r, mapG S fuel g kvs = some r → MapMatch S g kvs r :=
      fun g kvs r h => (sound S fuel).2.2 g kvs r h
    refine ⟨?_, ?_, ?_⟩
    · intro t v b h
      cases t with
      | cborOf inner seq =>
        cases v with
        | bytes bs =>
          simp only [checkTy] at h
          cases hd : CBOR.decodeContent seq bs with
          | none => simp [hd] at h; subst h; exact .cborUndecodable hd
          | some w =>
            cases hw : w.distinct
            · simp [hd, hw] at h; subst h; exact .cborDup hd hw
            · simp [hd, hw] at h; exact .cbor hd hw (ihT _ _ _ h)
        | _ => simp [checkTy] at h; subst h; exact .cborOther (by simp)
      | ref n args =>
        simp only [checkTy] at h
        split at h
        · exact .ref ‹_› (ihT _ _ _ h)
        · simp at h; subst h; exact .refNone ‹_›
      | param i => simp [checkTy] at h; subst h; exact .param
      | alt a c =>
        simp only [checkTy, Option.bind_eq_bind] at h
        cases ha : checkTy S fuel a v with
        | none => simp [ha] at h
        | some ra =>
          cases ra with
          | true => simp [ha] at h; subst h; exact .altL (ihT _ _ _ ha)
          | false => simp [ha] at h; exact .altR (ihT _ _ _ ha) (ihT _ _ _ h)
      | array g =>
        cases v with
        | array xs =>
          simp only [checkTy] at h
          cases hg : arrG S fuel g xs with
          | none => simp [hg] at h
          | some o => simp [hg] at h; subst h; exact .array (ihA _ _ _ hg)
        | _ => simp [checkTy] at h; subst h; exact .arrayOther (by simp)
      | map g =>
        cases v with
        | map kvs =>
          simp only [checkTy] at h
          cases hg : mapG S fuel g kvs with
          | none => simp [hg] at h
          | some o => simp [hg] at h; subst h; exact .map (ihM _ _ _ hg)
        | _ => simp [checkTy] at h; subst h; exact .mapOther (by simp)
      | tagIn num t =>
        cases v with
        | tag m w =>
          simp only [checkTy] at h
          split at h
          · exact .tagIn ‹_› (ihT _ _ _ h)
          · rename_i hp; simp at h; subst h; exact .tagInOther (by simpa using hp)
        | _ => simp [checkTy] at h; subst h; exact .tagInNot (by simp)
      | and a c =>
        simp only [checkTy, Option.bind_eq_bind] at h
        cases ha : checkTy S fuel a v with
        | none => simp [ha] at h
        | some ra =>
          cases ra with
          | false => simp [ha] at h; subst h; exact .andL (ihT _ _ _ ha)
          | true => simp only [ha, Option.bind_some, ite_true] at h; exact .and (ihT _ _ _ ha) (ihT _ _ _ h)
      | bitsOf ctl =>
        simp only [checkTy] at h
        cases hs : setBits v with
        | none => simp [hs] at h; subst h; exact .bitsOther hs
        | some ns => simp only [hs] at h; exact .bits hs (allBits_sound (fun _ _ hx => ihT _ _ _ hx) h)
      | _ => simp [checkTy] at h; subst h; exact .prim rfl
    · intro g xs r h
      cases g with
      | empty => simp [arrG] at h; subst h; exact .empty
      | entry o t =>
        simp only [arrG, Option.bind_eq_bind] at h
        cases hr : arrReps (checkTy S fuel t) o.hi xs with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨k, rest⟩ := p
          simp [hr] at h; subst h
          exact .entry (arrReps_sound (fun x b hx => ihT _ _ _ hx) hr)
      | kv o key t cut =>
        simp only [arrG, Option.bind_eq_bind] at h
        cases hr : arrReps (checkTy S fuel t) o.hi xs with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨k, rest⟩ := p
          simp [hr] at h; subst h
          exact .kv (arrReps_sound (fun x b hx => ihT _ _ _ hx) hr)
      | seq a b =>
        simp only [arrG, Option.bind_eq_bind] at h
        cases ha : arrG S fuel a xs with
        | none => simp [ha] at h
        | some oa =>
          cases oa with
          | none => simp [ha] at h; subst h; exact .seqFail (ihA _ _ _ ha)
          | some ys => simp [ha] at h; exact .seq (ihA _ _ _ ha) (ihA _ _ _ h)
      | alt a b =>
        simp only [arrG, Option.bind_eq_bind] at h
        cases ha : arrG S fuel a xs with
        | none => simp [ha] at h
        | some oa =>
          cases oa with
          | none => simp [ha] at h; exact .altR (ihA _ _ _ ha) (ihA _ _ _ h)
          | some ys => simp [ha] at h; subst h; exact .altL (ihA _ _ _ ha)
      | ref n args =>
        simp only [arrG] at h
        split at h
        · exact .ref ‹_› (ihA _ _ _ h)
        · simp at h; subst h; exact .refNone ‹_›
      | rep o g =>
        simp only [arrG] at h
        exact .rep (arrGReps_sound (fun _ _ hx => ihA _ _ _ hx) h)
    · intro g kvs r h
      have hf (t : Ty) : ∀ a b, checkTy S fuel t a = some b → Matches S t a b :=
        fun a b h => ihT _ _ _ h
      cases g with
      | empty => simp [mapG] at h; subst h; exact .empty
      | entry o t => simp [mapG] at h; subst h; exact .entryNoKey
      | kv o k v cut =>
        simp only [mapG] at h
        cases hr : mapReps (checkTy S fuel k) (checkTy S fuel v) cut (kvs.length + 1) o.hi kvs with
        | none => simp [hr] at h
        | some p => simp [hr] at h; subst h; exact .kv (mapReps_sound (hf _) (hf _) hr)
      | seq a b =>
        simp only [mapG, Option.bind_eq_bind] at h
        cases ha : mapG S fuel a kvs with
        | none => simp [ha] at h
        | some ra =>
          cases ra with
          | ok kvs' => simp [ha] at h; exact .seq (ihM _ _ _ ha) (ihM _ _ _ h)
          | fail => simp [ha] at h; subst h; exact .seqFail (ihM _ _ _ ha)
          | cut => simp [ha] at h; subst h; exact .seqCut (ihM _ _ _ ha)
      | alt a b =>
        simp only [mapG, Option.bind_eq_bind] at h
        cases ha : mapG S fuel a kvs with
        | none => simp [ha] at h
        | some ra =>
          cases ra with
          | ok kvs' => simp [ha] at h; subst h; exact .altL (ihM _ _ _ ha)
          | fail => simp [ha] at h; exact .altR (ihM _ _ _ ha) (ihM _ _ _ h)
          | cut => simp [ha] at h; subst h; exact .altCut (ihM _ _ _ ha)
      | ref n args =>
        simp only [mapG] at h
        split at h
        · exact .ref ‹_› (ihM _ _ _ h)
        · simp at h; subst h; exact .refNone ‹_›
      | rep o g =>
        simp only [mapG] at h
        exact .rep (mapGReps_sound (fun _ _ hx => ihM _ _ _ hx) h)

/-- `checkRoot` accepts exactly when keys are distinct and the root matches. -/
theorem checkRoot_eq_true {S : Schema} {fuel : Nat} {v : CBOR} :
    checkRoot S fuel v = some true ↔
      v.distinct = true ∧ checkTy S fuel (.ref S.root []) v = some true := by
  unfold checkRoot
  split <;> simp_all

/-- What `checkRoot` accepts is valid. -/
theorem valid_of_checkRoot {S : Schema} {fuel : Nat} {v : CBOR} (h : checkRoot S fuel v = some true) :
    Valid S v :=
  have h := checkRoot_eq_true.1 h
  ⟨h.1, ⟨(sound S fuel).1 _ _ _ h.2⟩⟩

theorem validate_sound {S : Schema} {v : CBOR} {fuel : Nat} (h : validate S v fuel = true) :
    Valid S v := by
  simp only [validate, beq_iff_eq] at h
  exact valid_of_checkRoot h


/-! ## Derivations of what the validator did -/

/-- The validator's outcome for `v` against `t`, with its derivation: why
matching gave that outcome, as the semantics says. `none` when out of fuel.
Building the derivation costs time in proportion to the data, whatever the
fuel. -/
def derive (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) : Option (Σ b, Matches S t v b) :=
  match h : checkTy S fuel t v with
  | some b => some ⟨b, (sound S fuel).1 t v b h⟩
  | none => none

/-- `derive` gives the validator's outcome. -/
theorem derive_outcome (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) :
    (derive S fuel t v).map (·.1) = checkTy S fuel t v := by
  unfold derive
  split <;> simp_all

/-- The derivation for the root of `S`: of the validator's outcome for the root
rule. -/
def deriveRoot (S : Schema) (v : CBOR) (fuel := defaultFuel) : Option (Σ b, Matches S (.ref S.root []) v b) :=
  derive S fuel (.ref S.root []) v

end Cwtch
