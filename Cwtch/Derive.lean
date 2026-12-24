import Cwtch.Soundness

/-!
# Derivations in one pass

`deriveTy` is the validator, `checkTy`, returning the derivation of its
outcome instead of the outcome alone (ADR 0009): each step builds its node of
the derivation from the derivations its own steps returned. `sound` builds
the same derivations from `checkTy`'s outcome, but finds each part's outcome
by running `checkTy` on that part again, so on nested data it costs the size
of the data times its depth; `deriveTy` costs the size of the derivation.

`deriveTy_fst` proves it gives `checkTy`'s outcome, running out of fuel
exactly when `checkTy` does. `derive` (Cwtch.Soundness) and the derivations
of accepted values use it at run time; `sound` stays as the proof that
derivations exist.

Each function here has the shape of the one it mirrors in
`Cwtch.Validator.Basic`, with `Option (Σ outcome, derivation)` for
`Option outcome`.
-/

namespace Cwtch

namespace Derive

variable {S : Schema}

/-! Which kind of item a value is, to prove it isn't another. -/

def isBytes : CBOR → Bool
  | .bytes _ => true
  | _ => false

def isArray : CBOR → Bool
  | .array _ => true
  | _ => false

def isMap : CBOR → Bool
  | .map _ => true
  | _ => false

def isTag : CBOR → Bool
  | .tag _ _ => true
  | _ => false

theorem not_bytes {v : CBOR} (h : ¬isBytes v = true) : ∀ b, v ≠ .bytes b := by
  rintro b rfl; simp [isBytes] at h

theorem not_array {v : CBOR} (h : ¬isArray v = true) : ∀ xs, v ≠ .array xs := by
  rintro xs rfl; simp [isArray] at h

theorem not_map {v : CBOR} (h : ¬isMap v = true) : ∀ kvs, v ≠ .map kvs := by
  rintro kvs rfl; simp [isMap] at h

theorem not_tag {v : CBOR} (h : ¬isTag v = true) : ∀ m w, v ≠ .tag m w := by
  rintro m w rfl; simp [isTag] at h

/-- As `arrReps`, with derivations. -/
def arrReps {t : Ty} (f : (x : CBOR) → Option (Σ b, Matches S t x b)) :
    (allow : Option Nat) → (xs : List CBOR) → Option (Σ p : Nat × List CBOR, ArrReps S t allow xs p.1 p.2)
  | allow, [] =>
    if h : allow = some 0 then some ⟨(0, []), by subst h; exact .full⟩ else some ⟨(0, []), .nil h⟩
  | allow, x :: xs =>
    if h : allow = some 0 then some ⟨(0, x :: xs), by subst h; exact .full⟩
    else match f x with
      | none => none
      | some ⟨false, d⟩ => some ⟨(0, x :: xs), .stop h d⟩
      | some ⟨true, d⟩ => match arrReps f (Occ.dec allow) xs with
        | none => none
        | some ⟨(k, r), dr⟩ => some ⟨(k + 1, r), .step h d dr⟩

/-- As `mapPick`, with derivations. -/
def mapPick {k v : Ty} (fk : (a : CBOR) → Option (Σ b, Matches S k a b))
    (fv : (b : CBOR) → Option (Σ r, Matches S v b r)) (cut : Bool) :
    (kvs : List (CBOR × CBOR)) → Option (Σ r, MapPick S k v cut kvs r)
  | [] => some ⟨.none, .nil⟩
  | (a, b) :: kvs =>
    match fk a with
    | none => none
    | some ⟨false, dk⟩ => (mapPick fk fv cut kvs).map fun ⟨r, d⟩ => ⟨r.cons (a, b), .skipKey dk d⟩
    | some ⟨true, dk⟩ =>
      match fv b with
      | none => none
      | some ⟨true, dv⟩ => some ⟨.found kvs, .hit dk dv⟩
      | some ⟨false, dv⟩ =>
        if hc : cut = true then some ⟨.cut, by subst hc; exact .cut dk dv⟩
        else (mapPick fk fv cut kvs).map fun ⟨r, d⟩ =>
          ⟨r.cons (a, b), by
            have : cut = false := by simpa using hc
            subst this; exact .skipValue dk dv d⟩

/-- As `mapReps`, with derivations. -/
def mapReps {k v : Ty} (fk : (a : CBOR) → Option (Σ b, Matches S k a b))
    (fv : (b : CBOR) → Option (Σ r, Matches S v b r)) (cut : Bool) :
    Nat → (allow : Option Nat) → (kvs : List (CBOR × CBOR)) →
      Option (Σ r, MapReps S k v cut allow kvs r)
  | 0, _, _ => none
  | budget + 1, allow, kvs =>
    if h : allow = some 0 then some ⟨some (0, kvs), by subst h; exact .full⟩
    else match mapPick fk fv cut kvs with
      | none => none
      | some ⟨.none, dp⟩ => some ⟨some (0, kvs), .stop h dp⟩
      | some ⟨.cut, dp⟩ => some ⟨none, .cut h dp⟩
      | some ⟨.found kvs', dp⟩ =>
        (mapReps fk fv cut budget (Occ.dec allow) kvs').map fun ⟨r, dr⟩ =>
          ⟨r.map fun (n, rest) => (n + 1, rest), .step h dp dr⟩

/-- As `allBits`, with derivations. -/
def allBits {ctl : Ty} (f : (x : CBOR) → Option (Σ b, Matches S ctl x b)) :
    (ns : List Nat) → Option (Σ r, BitsOk S ctl ns r)
  | [] => some ⟨true, .nil⟩
  | n :: ns =>
    match f (.uint n) with
    | none => none
    | some ⟨false, d⟩ => some ⟨false, .bad d⟩
    | some ⟨true, d⟩ => (allBits f ns).map fun ⟨r, dr⟩ => ⟨r, .ok d dr⟩

/-- As `arrGReps`, with derivations. -/
def arrGReps {g : Group} (f : (xs : List CBOR) → Option (Σ r, ArrMatch S g xs r)) :
    Nat → (lo : Nat) → (allow : Option Nat) → (xs : List CBOR) → Option (Σ r, ArrGReps S g lo allow xs r)
  | 0, _, _, _ => none
  | budget + 1, lo, allow, xs =>
    if h : allow = some 0 then some ⟨if lo = 0 then some xs else none, by subst h; exact .full⟩
    else match f xs with
      | none => none
      | some ⟨none, d⟩ => some ⟨_, .stop h d⟩
      | some ⟨some ys, d⟩ =>
        if hl : ys.length < xs.length then
          (arrGReps f budget (lo - 1) (Occ.dec allow) ys).map fun ⟨r, dr⟩ => ⟨r, .step h d hl dr⟩
        else some ⟨some xs, .empty h d (by omega)⟩

/-- As `mapGReps`, with derivations. -/
def mapGReps {g : Group} (f : (kvs : List (CBOR × CBOR)) → Option (Σ r, MapMatch S g kvs r)) :
    Nat → (lo : Nat) → (allow : Option Nat) → (kvs : List (CBOR × CBOR)) →
      Option (Σ r, MapGReps S g lo allow kvs r)
  | 0, _, _, _ => none
  | budget + 1, lo, allow, kvs =>
    if h : allow = some 0 then some ⟨if lo = 0 then .ok kvs else .fail, by subst h; exact .full⟩
    else match f kvs with
      | none => none
      | some ⟨.fail, d⟩ => some ⟨_, .stop h d⟩
      | some ⟨.cut, d⟩ => some ⟨.cut, .cut h d⟩
      | some ⟨.ok kvs', d⟩ =>
        if hl : kvs'.length < kvs.length then
          (mapGReps f budget (lo - 1) (Occ.dec allow) kvs').map fun ⟨r, dr⟩ => ⟨r, .step h d hl dr⟩
        else some ⟨.ok kvs, .empty h d (by omega)⟩


/-! ## The helpers give the validator's outcomes -/

theorem arrReps_fst {t : Ty} (f : (x : CBOR) → Option (Σ b, Matches S t x b)) :
    ∀ allow xs, (arrReps f allow xs).map (·.1) = Cwtch.arrReps (fun x => (f x).map (·.1)) allow xs
  | allow, [] => by by_cases h : allow = some 0 <;> simp [arrReps, Cwtch.arrReps, h]
  | allow, x :: xs => by
    by_cases h : allow = some 0
    · simp [arrReps, Cwtch.arrReps, h]
    have ih := (arrReps_fst f (Occ.dec allow) xs).symm
    rcases hx : f x with _ | ⟨_ | _, d⟩
    · simp [arrReps, Cwtch.arrReps, h, hx]
    · simp [arrReps, Cwtch.arrReps, h, hx]
    · rcases hr : arrReps f (Occ.dec allow) xs with _ | ⟨⟨k, r⟩, dr⟩ <;>
        simp_all [arrReps, Cwtch.arrReps]

theorem mapPick_fst {k v : Ty} (fk : (a : CBOR) → Option (Σ b, Matches S k a b))
    (fv : (b : CBOR) → Option (Σ r, Matches S v b r)) (cut : Bool) :
    ∀ kvs, (mapPick fk fv cut kvs).map (·.1) =
      Cwtch.mapPick (fun a => (fk a).map (·.1)) (fun b => (fv b).map (·.1)) cut kvs
  | [] => by simp [mapPick, Cwtch.mapPick]
  | (a, b) :: kvs => by
    have ih := (mapPick_fst fk fv cut kvs).symm
    rcases hk : fk a with _ | ⟨_ | _, dk⟩
    · simp [mapPick, Cwtch.mapPick, hk]
    · rcases hr : mapPick fk fv cut kvs with _ | ⟨r, dr⟩ <;> simp_all [mapPick, Cwtch.mapPick]
    · rcases hv : fv b with _ | ⟨_ | _, dv⟩
      · simp [mapPick, Cwtch.mapPick, hk, hv]
      · cases cut
        · rcases hr : mapPick fk fv false kvs with _ | ⟨r, dr⟩ <;> simp_all [mapPick, Cwtch.mapPick]
        · simp [mapPick, Cwtch.mapPick, hk, hv]
      · simp [mapPick, Cwtch.mapPick, hk, hv]

theorem mapReps_fst {k v : Ty} (fk : (a : CBOR) → Option (Σ b, Matches S k a b))
    (fv : (b : CBOR) → Option (Σ r, Matches S v b r)) (cut : Bool) :
    ∀ budget allow kvs, (mapReps fk fv cut budget allow kvs).map (·.1) =
      Cwtch.mapReps (fun a => (fk a).map (·.1)) (fun b => (fv b).map (·.1)) cut budget allow kvs
  | 0, _, _ => by simp [mapReps, Cwtch.mapReps]
  | budget + 1, allow, kvs => by
    by_cases h : allow = some 0
    · simp [mapReps, Cwtch.mapReps, h]
    have hp := (mapPick_fst fk fv cut kvs).symm
    have ih := mapReps_fst fk fv cut budget (Occ.dec allow)
    rcases hpk : mapPick fk fv cut kvs with _ | ⟨_ | _ | _, dp⟩
    · simp_all [mapReps, Cwtch.mapReps]
    · rename_i kvs'
      have ih' := (ih kvs').symm
      rcases hr : mapReps fk fv cut budget (Occ.dec allow) kvs' with _ | ⟨r, dr⟩ <;>
        simp_all [mapReps, Cwtch.mapReps]
    · simp_all [mapReps, Cwtch.mapReps]
    · simp_all [mapReps, Cwtch.mapReps]

theorem allBits_fst {ctl : Ty} (f : (x : CBOR) → Option (Σ b, Matches S ctl x b)) :
    ∀ ns, (allBits f ns).map (·.1) = Cwtch.allBits (fun x => (f x).map (·.1)) ns
  | [] => by simp [allBits, Cwtch.allBits]
  | n :: ns => by
    have ih := (allBits_fst f ns).symm
    rcases hx : f (.uint n) with _ | ⟨_ | _, d⟩
    · simp [allBits, Cwtch.allBits, hx]
    · simp [allBits, Cwtch.allBits, hx]
    · rcases hr : allBits f ns with _ | ⟨r, dr⟩ <;> simp_all [allBits, Cwtch.allBits]

theorem arrGReps_fst {g : Group} (f : (xs : List CBOR) → Option (Σ r, ArrMatch S g xs r)) :
    ∀ budget lo allow xs, (arrGReps f budget lo allow xs).map (·.1) =
      Cwtch.arrGReps (fun xs => (f xs).map (·.1)) budget lo allow xs
  | 0, _, _, _ => by simp [arrGReps, Cwtch.arrGReps]
  | budget + 1, lo, allow, xs => by
    by_cases h : allow = some 0
    · simp [arrGReps, Cwtch.arrGReps, h]
    rcases hx : f xs with _ | ⟨_ | ys, d⟩
    · simp [arrGReps, Cwtch.arrGReps, h, hx]
    · simp [arrGReps, Cwtch.arrGReps, h, hx]
    · have ih := (arrGReps_fst f budget (lo - 1) (Occ.dec allow) ys).symm
      by_cases hl : ys.length < xs.length
      · rcases hr : arrGReps f budget (lo - 1) (Occ.dec allow) ys with _ | ⟨r, dr⟩ <;>
          simp_all [arrGReps, Cwtch.arrGReps]
      · simp [arrGReps, Cwtch.arrGReps, h, hx, hl]

theorem mapGReps_fst {g : Group} (f : (kvs : List (CBOR × CBOR)) → Option (Σ r, MapMatch S g kvs r)) :
    ∀ budget lo allow kvs, (mapGReps f budget lo allow kvs).map (·.1) =
      Cwtch.mapGReps (fun kvs => (f kvs).map (·.1)) budget lo allow kvs
  | 0, _, _, _ => by simp [mapGReps, Cwtch.mapGReps]
  | budget + 1, lo, allow, kvs => by
    by_cases h : allow = some 0
    · simp [mapGReps, Cwtch.mapGReps, h]
    rcases hx : f kvs with _ | ⟨_ | _ | _, d⟩
    · simp [mapGReps, Cwtch.mapGReps, h, hx]
    · rename_i kvs'
      have ih := (mapGReps_fst f budget (lo - 1) (Occ.dec allow) kvs').symm
      by_cases hl : kvs'.length < kvs.length
      · rcases hr : mapGReps f budget (lo - 1) (Occ.dec allow) kvs' with _ | ⟨r, dr⟩ <;>
          simp_all [mapGReps, Cwtch.mapGReps]
      · simp [mapGReps, Cwtch.mapGReps, h, hx, hl]
    · simp [mapGReps, Cwtch.mapGReps, h, hx]
    · simp [mapGReps, Cwtch.mapGReps, h, hx]

end Derive

mutual
/-- As `checkTy`, with the derivation of the outcome. -/
def deriveTy (S : Schema) : Nat → (t : Ty) → (v : CBOR) → Option (Σ b, Matches S t v b)
  | 0, _, _ => none
  | fuel + 1, t, v =>
    match t, v with
    | .cborOf inner seq, .bytes b =>
      match hd : CBOR.decodeContent seq b with
      | some w =>
        if hw : w.distinct = true then
          (deriveTy S fuel inner w).map fun ⟨r, d⟩ => ⟨r, .cbor hd hw d⟩
        else some ⟨false, .cborDup hd (by simpa using hw)⟩
      | none => some ⟨false, .cborUndecodable hd⟩
    | .cborOf _ _, v =>
      if h : Derive.isBytes v = true then none else some ⟨false, .cborOther (Derive.not_bytes h)⟩
    | .ref n args, v =>
      match hn : S.type? n args with
      | some t => (deriveTy S fuel t v).map fun ⟨r, d⟩ => ⟨r, .ref hn d⟩
      | none => some ⟨false, .refNone hn⟩
    | .param _, _ => some ⟨false, .param⟩
    | .alt a b, v =>
      match deriveTy S fuel a v with
      | none => none
      | some ⟨true, da⟩ => some ⟨true, .altL da⟩
      | some ⟨false, da⟩ => (deriveTy S fuel b v).map fun ⟨r, db⟩ => ⟨r, .altR da db⟩
    | .array g, .array xs => (deriveArrG S fuel g xs).map fun ⟨o, d⟩ => ⟨arrDone o, .array d⟩
    | .array _, v => if h : Derive.isArray v = true then none else some ⟨false, .arrayOther (Derive.not_array h)⟩
    | .map g, .map kvs => (deriveMapG S fuel g kvs).map fun ⟨r, d⟩ => ⟨r.done, .map d⟩
    | .map _, v => if h : Derive.isMap v = true then none else some ⟨false, .mapOther (Derive.not_map h)⟩
    | .tagIn num t, .tag m w =>
      if hp : primMatch num (.uint m) = true then
        (deriveTy S fuel t w).map fun ⟨r, d⟩ => ⟨r, .tagIn hp d⟩
      else some ⟨false, .tagInOther (by simpa using hp)⟩
    | .tagIn _ _, v => if h : Derive.isTag v = true then none else some ⟨false, .tagInNot (Derive.not_tag h)⟩
    | .and a b, v =>
      match deriveTy S fuel a v with
      | none => none
      | some ⟨false, da⟩ => some ⟨false, .andL da⟩
      | some ⟨true, da⟩ => (deriveTy S fuel b v).map fun ⟨r, db⟩ => ⟨r, .and da db⟩
    | .bitsOf ctl, v =>
      match hs : setBits v with
      | some ns => (Derive.allBits (deriveTy S fuel ctl) ns).map fun ⟨r, d⟩ => ⟨r, .bits hs d⟩
      | none => some ⟨false, .bitsOther hs⟩
    | t, v => if h : t.isPrim = true then some ⟨_, .prim h⟩ else none

/-- As `arrG`, with the derivation of the outcome. -/
def deriveArrG (S : Schema) : Nat → (g : Group) → (xs : List CBOR) → Option (Σ r, ArrMatch S g xs r)
  | 0, _, _ => none
  | fuel + 1, g, xs =>
    match g with
    | .empty => some ⟨_, .empty⟩
    | .entry o t =>
      (Derive.arrReps (deriveTy S fuel t) o.hi xs).map fun ⟨_, d⟩ => ⟨_, .entry d⟩
    | .kv o _ t _ =>
      (Derive.arrReps (deriveTy S fuel t) o.hi xs).map fun ⟨_, d⟩ => ⟨_, .kv d⟩
    | .seq a b =>
      match deriveArrG S fuel a xs with
      | none => none
      | some ⟨some ys, da⟩ => (deriveArrG S fuel b ys).map fun ⟨r, db⟩ => ⟨r, .seq da db⟩
      | some ⟨none, da⟩ => some ⟨none, .seqFail da⟩
    | .alt a b =>
      match deriveArrG S fuel a xs with
      | none => none
      | some ⟨some ys, da⟩ => some ⟨some ys, .altL da⟩
      | some ⟨none, da⟩ => (deriveArrG S fuel b xs).map fun ⟨r, db⟩ => ⟨r, .altR da db⟩
    | .ref n args =>
      match hn : S.group? n args with
      | some g => (deriveArrG S fuel g xs).map fun ⟨r, d⟩ => ⟨r, .ref hn d⟩
      | none => some ⟨none, .refNone hn⟩
    | .rep o g =>
      (Derive.arrGReps (deriveArrG S fuel g) (xs.length + 1) o.lo o.hi xs).map fun ⟨r, d⟩ =>
        ⟨r, .rep d⟩

/-- As `mapG`, with the derivation of the outcome. -/
def deriveMapG (S : Schema) : Nat → (g : Group) → (kvs : List (CBOR × CBOR)) →
    Option (Σ r, MapMatch S g kvs r)
  | 0, _, _ => none
  | fuel + 1, g, kvs =>
    match g with
    | .empty => some ⟨_, .empty⟩
    | .entry _ _ => some ⟨_, .entryNoKey⟩
    | .kv o k v cut =>
      (Derive.mapReps (deriveTy S fuel k) (deriveTy S fuel v) cut (kvs.length + 1) o.hi kvs).map
        fun ⟨_, d⟩ => ⟨_, .kv d⟩
    | .seq a b =>
      match deriveMapG S fuel a kvs with
      | none => none
      | some ⟨.ok kvs', da⟩ => (deriveMapG S fuel b kvs').map fun ⟨r, db⟩ => ⟨r, .seq da db⟩
      | some ⟨.fail, da⟩ => some ⟨.fail, .seqFail da⟩
      | some ⟨.cut, da⟩ => some ⟨.cut, .seqCut da⟩
    | .alt a b =>
      match deriveMapG S fuel a kvs with
      | none => none
      | some ⟨.ok rest, da⟩ => some ⟨.ok rest, .altL da⟩
      | some ⟨.cut, da⟩ => some ⟨.cut, .altCut da⟩
      | some ⟨.fail, da⟩ => (deriveMapG S fuel b kvs).map fun ⟨r, db⟩ => ⟨r, .altR da db⟩
    | .ref n args =>
      match hn : S.group? n args with
      | some g => (deriveMapG S fuel g kvs).map fun ⟨r, d⟩ => ⟨r, .ref hn d⟩
      | none => some ⟨.fail, .refNone hn⟩
    | .rep o g =>
      (Derive.mapGReps (deriveMapG S fuel g) (kvs.length + 1) o.lo o.hi kvs).map fun ⟨r, d⟩ =>
        ⟨r, .rep d⟩
end

end Cwtch

namespace Cwtch

/-- `deriveTy`, `deriveArrG` and `deriveMapG` give the validator's outcomes,
and run out of fuel exactly when it does. -/
theorem deriveTy_fst (S : Schema) : ∀ fuel,
    (∀ t v, (deriveTy S fuel t v).map (·.1) = checkTy S fuel t v) ∧
    (∀ g xs, (deriveArrG S fuel g xs).map (·.1) = arrG S fuel g xs) ∧
    (∀ g kvs, (deriveMapG S fuel g kvs).map (·.1) = mapG S fuel g kvs)
  | 0 => ⟨fun _ _ => by simp [deriveTy, checkTy], fun _ _ => by simp [deriveArrG, arrG],
      fun _ _ => by simp [deriveMapG, mapG]⟩
  | fuel + 1 => by
    obtain ⟨ihT, ihA, ihM⟩ := deriveTy_fst S fuel
    have hT (t : Ty) : (fun x => (deriveTy S fuel t x).map (·.1)) = checkTy S fuel t := funext (ihT t)
    have hA (g : Group) : (fun xs => (deriveArrG S fuel g xs).map (·.1)) = arrG S fuel g := funext (ihA g)
    have hM (g : Group) : (fun kvs => (deriveMapG S fuel g kvs).map (·.1)) = mapG S fuel g :=
      funext (ihM g)
    refine ⟨fun t v => ?_, fun g xs => ?_, fun g kvs => ?_⟩
    · cases t with
      | cborOf inner seq =>
        cases v
        all_goals try simp [deriveTy, checkTy, Derive.isBytes]
        split
        · next w hd =>
          simp only [hd]
          by_cases hw : w.distinct = true
          · rw [← ihT inner w]; rcases deriveTy S fuel inner w with _ | ⟨r, d⟩ <;> simp [hw]
          · simp [hw]
        · next hd => simp [hd]
      | ref n args =>
        simp only [deriveTy, checkTy]
        split
        · next t ht => simp only [ht]; rw [← ihT t v]; rcases deriveTy S fuel t v with _ | ⟨r, d⟩ <;> simp
        · next ht => simp [ht]
      | alt a b =>
        simp only [deriveTy, checkTy]
        rw [← ihT a v, ← ihT b v]
        rcases deriveTy S fuel a v with _ | ⟨_ | _, da⟩ <;> simp
        rcases deriveTy S fuel b v with _ | ⟨r, db⟩ <;> simp
      | and a b =>
        simp only [deriveTy, checkTy]
        rw [← ihT a v, ← ihT b v]
        rcases deriveTy S fuel a v with _ | ⟨_ | _, da⟩ <;> simp
        rcases deriveTy S fuel b v with _ | ⟨r, db⟩ <;> simp
      | array g =>
        cases v
        all_goals try simp [deriveTy, checkTy, Derive.isArray]
        rename_i xs
        rw [← ihA g xs]; rcases deriveArrG S fuel g xs with _ | ⟨o, d⟩ <;> simp
      | map g =>
        cases v
        all_goals try simp [deriveTy, checkTy, Derive.isMap]
        rename_i kvs
        rw [← ihM g kvs]; rcases deriveMapG S fuel g kvs with _ | ⟨o, d⟩ <;> simp
      | tagIn num t =>
        cases v
        all_goals try simp [deriveTy, checkTy, Derive.isTag]
        rename_i m w
        by_cases hp : primMatch num (.uint m) = true
        · rw [← ihT t w]; rcases deriveTy S fuel t w with _ | ⟨r, d⟩ <;> simp [hp]
        · simp [hp]
      | bitsOf ctl =>
        simp only [deriveTy, checkTy]
        split
        · next ns hs =>
          simp only [hs]
          rw [← hT ctl, ← Derive.allBits_fst]
          rcases Derive.allBits (deriveTy S fuel ctl) ns with _ | ⟨r, d⟩ <;> simp
        · next hs => simp [hs]
      | _ => simp [deriveTy, checkTy, Ty.isPrim]
    · cases g with
      | empty => simp [deriveArrG, arrG]
      | entry o t | kv o _ t _ =>
        simp only [deriveArrG, arrG]
        rw [← hT t, ← Derive.arrReps_fst]
        rcases Derive.arrReps (deriveTy S fuel t) o.hi xs with _ | ⟨⟨k, r⟩, d⟩ <;> simp
      | seq a b =>
        simp only [deriveArrG, arrG]
        rw [← ihA a xs]
        rcases deriveArrG S fuel a xs with _ | ⟨_ | ys, da⟩ <;> simp
        rw [← ihA b ys]; rcases deriveArrG S fuel b ys with _ | ⟨r, db⟩ <;> simp
      | alt a b =>
        simp only [deriveArrG, arrG]
        rw [← ihA a xs]
        rcases deriveArrG S fuel a xs with _ | ⟨_ | ys, da⟩ <;> simp
        rw [← ihA b xs]; rcases deriveArrG S fuel b xs with _ | ⟨r, db⟩ <;> simp
      | ref n args =>
        simp only [deriveArrG, arrG]
        split
        · next g hg => simp only [hg]; rw [← ihA g xs]; rcases deriveArrG S fuel g xs with _ | ⟨r, d⟩ <;> simp
        · next hg => simp [hg]
      | rep o g =>
        simp only [deriveArrG, arrG]
        rw [← hA g, ← Derive.arrGReps_fst]
        rcases Derive.arrGReps (deriveArrG S fuel g) (xs.length + 1) o.lo o.hi xs with _ | ⟨r, d⟩ <;> simp
    · cases g with
      | empty => simp [deriveMapG, mapG]
      | entry o t => simp [deriveMapG, mapG]
      | kv o k v cut =>
        simp only [deriveMapG, mapG]
        rw [← hT k, ← hT v, ← Derive.mapReps_fst]
        rcases Derive.mapReps (deriveTy S fuel k) (deriveTy S fuel v) cut (kvs.length + 1) o.hi kvs
          with _ | ⟨r, d⟩ <;> simp
      | seq a b =>
        simp only [deriveMapG, mapG]
        rw [← ihM a kvs]
        rcases deriveMapG S fuel a kvs with _ | ⟨_ | _ | _, da⟩ <;> simp
        rename_i kvs'
        rw [← ihM b kvs']; rcases deriveMapG S fuel b kvs' with _ | ⟨r, db⟩ <;> simp
      | alt a b =>
        simp only [deriveMapG, mapG]
        rw [← ihM a kvs]
        rcases deriveMapG S fuel a kvs with _ | ⟨_ | _ | _, da⟩ <;> simp
        rw [← ihM b kvs]; rcases deriveMapG S fuel b kvs with _ | ⟨r, db⟩ <;> simp
      | ref n args =>
        simp only [deriveMapG, mapG]
        split
        · next g hg => simp only [hg]; rw [← ihM g kvs]; rcases deriveMapG S fuel g kvs with _ | ⟨r, d⟩ <;> simp
        · next hg => simp [hg]
      | rep o g =>
        simp only [deriveMapG, mapG]
        rw [← hM g, ← Derive.mapGReps_fst]
        rcases Derive.mapGReps (deriveMapG S fuel g) (kvs.length + 1) o.lo o.hi kvs with _ | ⟨r, d⟩ <;> simp

end Cwtch

/-! ## Derivations of what the validator did -/

namespace Cwtch

/-- The validator's outcome for `v` against `t`, with its derivation: why
matching gave that outcome, as the semantics says. `none` when out of fuel.
It costs the size of the derivation, whatever the fuel. -/
def derive (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) : Option (Σ b, Matches S t v b) :=
  deriveTy S fuel t v

/-- `derive` gives the validator's outcome. -/
theorem derive_outcome (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) :
    (derive S fuel t v).map (·.1) = checkTy S fuel t v :=
  (deriveTy_fst S fuel).1 t v

/-- The derivation for the root of `S`: of the validator's outcome for the root
rule. -/
def deriveRoot (S : Schema) (v : CBOR) (fuel := defaultFuel) : Option (Σ b, Matches S (.ref S.root []) v b) :=
  derive S fuel (.ref S.root []) v

/-- The derivation of an outcome of the validator, built in one pass: what
`sound` gives, without running the validator again on each part. -/
def Matches.of {S : Schema} {fuel : Nat} {t : Ty} {v : CBOR} {b : Bool}
    (h : checkTy S fuel t v = some b) : Matches S t v b :=
  match hd : deriveTy S fuel t v with
  | some ⟨b', d⟩ =>
    have : b' = b := by
      have := (deriveTy_fst S fuel).1 t v
      rw [hd, h] at this
      simpa using this
    this ▸ d
  | none => absurd ((deriveTy_fst S fuel).1 t v) (by rw [hd, h]; simp)

end Cwtch
