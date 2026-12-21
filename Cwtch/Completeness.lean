import Cwtch.Soundness

/-!
# The validator is complete

Every outcome of the semantics is what the validator computes, given enough
fuel. With `Cwtch.Soundness`, the validator decides the semantics:
`Valid S v ↔ ∃ fuel, validate S v fuel = true`. It follows that the semantics
is deterministic: an item matches a type with at most one outcome.
-/

namespace Cwtch

/-! ## More fuel gives the same outcome -/

/-- `g` gives every outcome `f` gives. -/
def Extends (f g : CBOR → Option Bool) : Prop := ∀ x b, f x = some b → g x = some b

/-- Binding keeps an outcome when both its parts do. -/
theorem bind_mono {x y : Option α} {f g : α → Option β} {b : β}
    (hxy : ∀ a, x = some a → y = some a) (hfg : ∀ a, f a = some b → g a = some b)
    (h : x >>= f = some b) : y >>= g = some b := by
  cases x with
  | none => simp at h
  | some a => simp at h; simp [hxy a rfl, hfg a h]

theorem map_mono {x y : Option α} {f : α → β} {b : β}
    (hxy : ∀ a, x = some a → y = some a) (h : f <$> x = some b) : f <$> y = some b := by
  cases x with
  | none => simp at h
  | some a => simp at h; simp [hxy a rfl, h]

theorem arrReps_mono {f g : CBOR → Option Bool} (hfg : Extends f g) :
    ∀ {xs allow r}, arrReps f allow xs = some r → arrReps g allow xs = some r := by
  intro xs
  induction xs with
  | nil => intro allow r h; simpa [arrReps] using h
  | cons x xs ih =>
    intro allow r h
    by_cases hne : allow = some 0
    · subst hne; simpa [arrReps] using h
    · simp only [arrReps, hne, ite_false] at h ⊢
      refine bind_mono (hfg x) (fun b h => ?_) h
      cases b
      · exact h
      · exact bind_mono (fun _ => ih) (fun _ h => h) h

theorem mapPick_mono {fk fv gk gv : CBOR → Option Bool} {cut : Bool}
    (hk : Extends fk gk) (hv : Extends fv gv) :
    ∀ {kvs r}, mapPick fk fv cut kvs = some r → mapPick gk gv cut kvs = some r := by
  intro kvs
  induction kvs with
  | nil => intro r h; simpa [mapPick] using h
  | cons p kvs ih =>
    obtain ⟨a, b⟩ := p
    intro r h
    simp only [mapPick] at h ⊢
    refine bind_mono (hk a) (fun kb h => ?_) h
    cases kb
    · exact bind_mono (fun _ => ih) (fun _ h => h) h
    · refine bind_mono (hv b) (fun vb h => ?_) h
      cases vb <;> cases cut
      · exact bind_mono (fun _ => ih) (fun _ h => h) h
      all_goals exact h

theorem mapReps_mono {fk fv gk gv : CBOR → Option Bool} {cut : Bool}
    (hk : Extends fk gk) (hv : Extends fv gv) :
    ∀ {budget allow kvs r}, mapReps fk fv cut budget allow kvs = some r →
      mapReps gk gv cut budget allow kvs = some r := by
  intro budget
  induction budget with
  | zero => intro allow kvs r h; simp [mapReps] at h
  | succ budget ih =>
    intro allow kvs r h
    by_cases hne : allow = some 0
    · subst hne; simpa [mapReps] using h
    · simp only [mapReps, hne, ite_false] at h ⊢
      refine bind_mono (fun _ => mapPick_mono hk hv) (fun p h => ?_) h
      cases p with
      | found => exact bind_mono (fun _ => ih) (fun _ h => h) h
      | none | cut => exact h

theorem allBits_mono {f g : CBOR → Option Bool} (hfg : Extends f g) :
    ∀ {ns r}, allBits f ns = some r → allBits g ns = some r := by
  intro ns
  induction ns with
  | nil => intro r h; simpa [allBits] using h
  | cons n ns ih =>
    intro r h
    simp only [allBits] at h ⊢
    refine bind_mono (hfg _) (fun b h => ?_) h
    cases b
    · exact h
    · exact ih h

theorem arrGReps_mono {f g : List CBOR → Option (Option (List CBOR))}
    (hfg : ∀ xs r, f xs = some r → g xs = some r) :
    ∀ {budget lo allow xs r}, arrGReps f budget lo allow xs = some r → arrGReps g budget lo allow xs = some r := by
  intro budget
  induction budget with
  | zero => intro lo allow xs r h; simp [arrGReps] at h
  | succ budget ih =>
    intro lo allow xs r h
    by_cases hne : allow = some 0
    · subst hne; simpa [arrGReps] using h
    · simp only [arrGReps, hne, ite_false] at h ⊢
      refine bind_mono (hfg xs) (fun o h => ?_) h
      cases o with
      | none => exact h
      | some ys =>
        by_cases hl : ys.length < xs.length
        · simp only [hl, ite_true] at h ⊢; exact ih h
        · simpa [hl] using h

theorem mapGReps_mono {f g : List (CBOR × CBOR) → Option MapOut}
    (hfg : ∀ kvs r, f kvs = some r → g kvs = some r) :
    ∀ {budget lo allow kvs r}, mapGReps f budget lo allow kvs = some r →
      mapGReps g budget lo allow kvs = some r := by
  intro budget
  induction budget with
  | zero => intro lo allow kvs r h; simp [mapGReps] at h
  | succ budget ih =>
    intro lo allow kvs r h
    by_cases hne : allow = some 0
    · subst hne; simpa [mapGReps] using h
    · simp only [mapGReps, hne, ite_false] at h ⊢
      refine bind_mono (hfg kvs) (fun o h => ?_) h
      cases o with
      | fail | cut => exact h
      | ok kvs' =>
        by_cases hl : kvs'.length < kvs.length
        · simp only [hl, ite_true] at h ⊢; exact ih h
        · simpa [hl] using h

theorem mono (S : Schema) : ∀ fuel,
    (∀ m, fuel ≤ m → ∀ t v b, checkTy S fuel t v = some b → checkTy S m t v = some b) ∧
    (∀ m, fuel ≤ m → ∀ g xs r, arrG S fuel g xs = some r → arrG S m g xs = some r) ∧
    (∀ m, fuel ≤ m → ∀ g kvs r, mapG S fuel g kvs = some r → mapG S m g kvs = some r) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_⟩ <;>
      simp [checkTy, arrG, mapG] at h
  | succ fuel ih =>
    obtain ⟨ihT, ihA, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> intro m hm <;> obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    all_goals have hle : fuel ≤ m := by omega
    all_goals have hext (t : Ty) : Extends (checkTy S fuel t) (checkTy S m t) :=
      fun x b h => ihT m hle _ _ _ h
    · intro t v b h
      cases t with
      | cborOf inner seq =>
        cases v with
        | bytes bs =>
          simp only [checkTy] at h ⊢
          cases hd : CBOR.decodeContent seq bs with
          | none => simpa [hd] using h
          | some w =>
            simp only [hd] at h ⊢
            split at h
            · rename_i hw; simp only [hw, ↓reduceIte]; exact ihT m hle _ _ _ h
            · rename_i hw; simp only [hw]; exact h
        | _ => simpa [checkTy] using h
      | ref n args =>
        simp only [checkTy] at h ⊢
        cases hty : S.type? n args with
        | none => simpa [hty] using h
        | some t => simp only [hty] at h ⊢; exact ihT m hle _ _ _ h
      | alt a c =>
        simp only [checkTy] at h ⊢
        refine bind_mono (ihT m hle _ _) (fun ra h => ?_) h
        cases ra
        · exact ihT m hle _ _ _ h
        · exact h
      | array g =>
        cases v with
        | array xs => simp only [checkTy] at h ⊢; exact map_mono (ihA m hle _ _) h
        | _ => simpa [checkTy] using h
      | map g =>
        cases v with
        | map kvs => simp only [checkTy] at h ⊢; exact map_mono (ihM m hle _ _) h
        | _ => simpa [checkTy] using h
      | tagIn num t =>
        cases v with
        | tag k w =>
          simp only [checkTy] at h ⊢
          split at h
          · rename_i heq; simp only [heq, ite_true]; exact ihT m hle _ _ _ h
          · rename_i heq; simpa [heq] using h
        | _ => simpa [checkTy] using h
      | and a c =>
        simp only [checkTy] at h ⊢
        refine bind_mono (ihT m hle _ _) (fun ra h => ?_) h
        cases ra
        · exact h
        · exact ihT m hle _ _ _ h
      | bitsOf ctl =>
        simp only [checkTy] at h ⊢
        cases hs : setBits v with
        | none => simpa [hs] using h
        | some ns => simp only [hs] at h ⊢; exact allBits_mono (hext ctl) h
      | _ => simpa [checkTy] using h
    · intro g xs r h
      cases g with
      | empty => simpa [arrG] using h
      | entry o t | kv o _ t _ =>
        simp only [arrG] at h ⊢
        exact bind_mono (fun _ => arrReps_mono (hext t)) (fun _ h => h) h
      | seq a b =>
        simp only [arrG] at h ⊢
        refine bind_mono (ihA m hle _ _) (fun oa h => ?_) h
        cases oa
        · exact h
        · exact ihA m hle _ _ _ h
      | alt a b =>
        simp only [arrG] at h ⊢
        refine bind_mono (ihA m hle _ _) (fun oa h => ?_) h
        cases oa
        · exact ihA m hle _ _ _ h
        · exact h
      | ref n args =>
        simp only [arrG] at h ⊢
        cases hgr : S.group? n args with
        | none => simpa [hgr] using h
        | some g => simp only [hgr] at h ⊢; exact ihA m hle _ _ _ h
      | rep o g =>
        simp only [arrG] at h ⊢
        exact arrGReps_mono (fun _ _ hx => ihA m hle _ _ _ hx) h
    · intro g kvs r h
      cases g with
      | empty => simpa [mapG] using h
      | entry o t => simpa [mapG] using h
      | kv o k v cut =>
        simp only [mapG] at h ⊢
        exact map_mono (fun _ => mapReps_mono (hext _) (hext _)) h
      | seq a b =>
        simp only [mapG] at h ⊢
        refine bind_mono (ihM m hle _ _) (fun ra h => ?_) h
        cases ra with
        | ok => exact ihM m hle _ _ _ h
        | fail | cut => exact h
      | alt a b =>
        simp only [mapG] at h ⊢
        refine bind_mono (ihM m hle _ _) (fun ra h => ?_) h
        cases ra with
        | fail => exact ihM m hle _ _ _ h
        | ok | cut => exact h
      | ref n args =>
        simp only [mapG] at h ⊢
        cases hgr : S.group? n args with
        | none => simpa [hgr] using h
        | some g => simp only [hgr] at h ⊢; exact ihM m hle _ _ _ h
      | rep o g =>
        simp only [mapG] at h ⊢
        exact mapGReps_mono (fun _ _ hx => ihM m hle _ _ _ hx) h

theorem checkTy_le {S : Schema} {n m : Nat} {t : Ty} {v : CBOR} {b : Bool}
    (h : checkTy S n t v = some b) (hle : n ≤ m) : checkTy S m t v = some b :=
  (mono S n).1 m hle _ _ _ h

theorem arrG_le {S : Schema} {n m : Nat} {g : Group} {xs : List CBOR} {r : Option (List CBOR)}
    (h : arrG S n g xs = some r) (hle : n ≤ m) : arrG S m g xs = some r :=
  (mono S n).2.1 m hle _ _ _ h

theorem mapG_le {S : Schema} {n m : Nat} {g : Group} {kvs : List (CBOR × CBOR)} {r : MapOut}
    (h : mapG S n g kvs = some r) (hle : n ≤ m) : mapG S m g kvs = some r :=
  (mono S n).2.2 m hle _ _ _ h

theorem extends_le {S : Schema} {n m : Nat} (t : Ty) (hle : n ≤ m) :
    Extends (checkTy S n t) (checkTy S m t) := fun _ _ h => checkTy_le h hle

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

/-! ## Every derivation is computed -/

mutual
theorem matches_complete {S : Schema} : ∀ {t v b}, Matches S t v b → ∃ n, checkTy S n t v = some b
  | t, v, _, .prim h => ⟨1, by cases t <;> simp_all [Ty.isPrim, checkTy]⟩
  | _, _, _, .cbor hd hw d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n + 1, by simp [checkTy, hd, hw, hn]⟩
  | _, _, _, .cborUndecodable hd => ⟨1, by simp [checkTy, hd]⟩
  | _, _, _, .cborDup hd hw => ⟨1, by simp [checkTy, hd, hw]⟩
  | _, v, _, .cborOther hv => ⟨1, by cases v <;> simp_all [checkTy]⟩
  | _, _, _, .ref hty d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n + 1, by simp [checkTy, hty, hn]⟩
  | _, _, _, .refNone hty => ⟨1, by simp [checkTy, hty]⟩
  | _, _, _, .param => ⟨1, by simp [checkTy]⟩
  | _, _, _, .altL d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n + 1, by simp [checkTy, hn]⟩
  | _, _, _, .altR d1 d2 => by
    obtain ⟨n1, h1⟩ := matches_complete d1
    obtain ⟨n2, h2⟩ := matches_complete d2
    refine ⟨n1 + n2 + 1, ?_⟩
    simp [checkTy, checkTy_le h1 (by omega : n1 ≤ n1 + n2), checkTy_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, .array d => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n + 1, by simp [checkTy, hn]⟩
  | _, v, _, .arrayOther hv => ⟨1, by cases v <;> simp_all [checkTy]⟩
  | _, _, _, .map d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [checkTy, hn]⟩
  | _, v, _, .mapOther hv => ⟨1, by cases v <;> simp_all [checkTy]⟩
  | _, _, _, .tagIn hp d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n + 1, by simp [checkTy, hp, hn]⟩
  | _, _, _, .tagInOther hp => ⟨1, by simp [checkTy, hp]⟩
  | _, v, _, .tagInNot hv => ⟨1, by cases v <;> simp_all [checkTy]⟩
  | _, _, _, .andL d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n + 1, by simp [checkTy, hn]⟩
  | _, _, _, .and d1 d2 => by
    obtain ⟨n1, h1⟩ := matches_complete d1
    obtain ⟨n2, h2⟩ := matches_complete d2
    refine ⟨n1 + n2 + 1, ?_⟩
    simp [checkTy, checkTy_le h1 (by omega : n1 ≤ n1 + n2), checkTy_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, .bitsOther hs => ⟨1, by simp [checkTy, hs]⟩
  | _, _, _, .bits hs db => by
    obtain ⟨n, hn⟩ := bitsOk_complete db
    exact ⟨n + 1, by simp [checkTy, hs, hn]⟩

theorem bitsOk_complete {S : Schema} : ∀ {ctl ns r}, BitsOk S ctl ns r →
    ∃ n, allBits (checkTy S n ctl) ns = some r
  | _, _, _, .nil => ⟨0, by simp [allBits]⟩
  | _, _, _, .ok d db => by
    obtain ⟨n1, h1⟩ := matches_complete d
    obtain ⟨n2, h2⟩ := bitsOk_complete db
    refine ⟨n1 + n2, ?_⟩
    simp [allBits, checkTy_le h1 (by omega : n1 ≤ n1 + n2),
      allBits_mono (extends_le _ (by omega : n2 ≤ n1 + n2)) h2]
  | _, _, _, .bad d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n, by simp [allBits, hn]⟩

theorem arrReps_complete {S : Schema} : ∀ {t allow xs k r}, ArrReps S t allow xs k r →
    ∃ n, arrReps (checkTy S n t) allow xs = some (k, r)
  | _, _, xs, _, _, .full => ⟨0, by cases xs <;> simp [arrReps]⟩
  | _, _, _, _, _, .nil _ => ⟨0, by simp [arrReps]⟩
  | _, _, _, _, _, .stop hne d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n, by simp [arrReps, hne, hn]⟩
  | _, _, _, _, _, .step hne d dr => by
    obtain ⟨n1, h1⟩ := matches_complete d
    obtain ⟨n2, h2⟩ := arrReps_complete dr
    refine ⟨n1 + n2, ?_⟩
    simp [arrReps, hne, checkTy_le h1 (by omega : n1 ≤ n1 + n2),
      arrReps_mono (extends_le _ (by omega : n2 ≤ n1 + n2)) h2]

theorem arrMatch_complete {S : Schema} : ∀ {g xs r}, ArrMatch S g xs r → ∃ n, arrG S n g xs = some r
  | _, _, _, .empty => ⟨1, by simp [arrG]⟩
  | _, _, _, .entry d => by
    obtain ⟨n, hn⟩ := arrReps_complete d
    exact ⟨n + 1, by simp [arrG, hn]⟩
  | _, _, _, .kv d => by
    obtain ⟨n, hn⟩ := arrReps_complete d
    exact ⟨n + 1, by simp [arrG, hn]⟩
  | _, _, _, .seq d1 d2 => by
    obtain ⟨n1, h1⟩ := arrMatch_complete d1
    obtain ⟨n2, h2⟩ := arrMatch_complete d2
    refine ⟨n1 + n2 + 1, ?_⟩
    simp [arrG, arrG_le h1 (by omega : n1 ≤ n1 + n2), arrG_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, .seqFail d => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n + 1, by simp [arrG, hn]⟩
  | _, _, _, .altL d => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n + 1, by simp [arrG, hn]⟩
  | _, _, _, .altR d1 d2 => by
    obtain ⟨n1, h1⟩ := arrMatch_complete d1
    obtain ⟨n2, h2⟩ := arrMatch_complete d2
    refine ⟨n1 + n2 + 1, ?_⟩
    simp [arrG, arrG_le h1 (by omega : n1 ≤ n1 + n2), arrG_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, .ref hg d => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n + 1, by simp [arrG, hg, hn]⟩
  | _, _, _, .refNone hg => ⟨1, by simp [arrG, hg]⟩
  | _, xs, _, .rep d => by
    obtain ⟨n, hn⟩ := arrGReps_complete d
    exact ⟨n + 1, by simp [arrG, hn xs.length (Nat.le_refl _)]⟩

theorem arrGReps_complete {S : Schema} : ∀ {g lo allow xs r}, ArrGReps S g lo allow xs r →
    ∃ n, ∀ b, xs.length ≤ b → arrGReps (arrG S n g) (b + 1) lo allow xs = some r
  | _, _, _, _, _, .full => ⟨0, fun _ _ => by simp [arrGReps]⟩
  | _, _, _, _, _, .stop hne d => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n, fun _ _ => by simp [arrGReps, hne, hn]⟩
  | _, _, _, _, _, .empty hne d hl => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n, fun _ _ => by simp [arrGReps, hne, hn, show ¬ _ < _ from Nat.not_lt.mpr hl]⟩
  | _, _, _, _, _, .step hne d hl dr => by
    obtain ⟨n1, h1⟩ := arrMatch_complete d
    obtain ⟨n2, h2⟩ := arrGReps_complete dr
    refine ⟨n1 + n2, fun b hb => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hr := arrGReps_mono (fun _ _ hx => arrG_le hx (by omega : n2 ≤ n1 + n2)) (h2 b (by omega))
    rw [arrGReps]; simp [hne, arrG_le h1 (by omega : n1 ≤ n1 + n2), hl, hr]

theorem mapPick_complete {S : Schema} : ∀ {k v cut kvs r}, MapPick S k v cut kvs r →
    ∃ n, mapPick (checkTy S n k) (checkTy S n v) cut kvs = some r
  | _, _, _, _, _, .nil => ⟨0, by simp [mapPick]⟩
  | _, _, _, _, _, .hit dk dv => by
    obtain ⟨n1, h1⟩ := matches_complete dk
    obtain ⟨n2, h2⟩ := matches_complete dv
    refine ⟨n1 + n2, ?_⟩
    simp [mapPick, checkTy_le h1 (by omega : n1 ≤ n1 + n2), checkTy_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, _, _, .cut dk dv => by
    obtain ⟨n1, h1⟩ := matches_complete dk
    obtain ⟨n2, h2⟩ := matches_complete dv
    refine ⟨n1 + n2, ?_⟩
    simp [mapPick, checkTy_le h1 (by omega : n1 ≤ n1 + n2), checkTy_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, _, _, .skipKey dk dr => by
    obtain ⟨n1, h1⟩ := matches_complete dk
    obtain ⟨n2, h2⟩ := mapPick_complete dr
    refine ⟨n1 + n2, ?_⟩
    simp [mapPick, checkTy_le h1 (by omega : n1 ≤ n1 + n2),
      mapPick_mono (extends_le _ (by omega : n2 ≤ n1 + n2)) (extends_le _ (by omega : n2 ≤ n1 + n2)) h2]
  | _, _, _, _, _, .skipValue dk dv dr => by
    obtain ⟨n1, h1⟩ := matches_complete dk
    obtain ⟨n2, h2⟩ := matches_complete dv
    obtain ⟨n3, h3⟩ := mapPick_complete dr
    refine ⟨n1 + n2 + n3, ?_⟩
    simp [mapPick, checkTy_le h1 (by omega : n1 ≤ n1 + n2 + n3), checkTy_le h2 (by omega : n2 ≤ n1 + n2 + n3),
      mapPick_mono (extends_le _ (by omega : n3 ≤ n1 + n2 + n3))
        (extends_le _ (by omega : n3 ≤ n1 + n2 + n3)) h3]

theorem mapReps_complete {S : Schema} : ∀ {k v cut allow kvs r}, MapReps S k v cut allow kvs r →
    ∃ n, ∀ b, kvs.length ≤ b → mapReps (checkTy S n k) (checkTy S n v) cut (b + 1) allow kvs = some r
  | _, _, _, _, _, _, .full => ⟨0, fun _ _ => by simp [mapReps]⟩
  | _, _, _, _, _, _, .stop hne dp => by
    obtain ⟨n, hn⟩ := mapPick_complete dp
    exact ⟨n, fun _ _ => by simp [mapReps, hne, hn]⟩
  | _, _, _, _, _, _, .cut hne dp => by
    obtain ⟨n, hn⟩ := mapPick_complete dp
    exact ⟨n, fun _ _ => by simp [mapReps, hne, hn]⟩
  | _, _, _, _, _, _, .step hne dp dr => by
    obtain ⟨n1, h1⟩ := mapPick_complete dp
    obtain ⟨n2, h2⟩ := mapReps_complete dr
    refine ⟨n1 + n2, fun b hb => ?_⟩
    have hp := mapPick_mono (extends_le _ (by omega : n1 ≤ n1 + n2)) (extends_le _ (by omega : n1 ≤ n1 + n2)) h1
    have hlen := mapPick_found_length hp
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hr := mapReps_mono (extends_le _ (by omega : n2 ≤ n1 + n2)) (extends_le _ (by omega : n2 ≤ n1 + n2))
      (h2 b (by omega))
    rw [mapReps]; simp [hne, hp, hr]

theorem mapMatch_complete {S : Schema} : ∀ {g kvs r}, MapMatch S g kvs r → ∃ n, mapG S n g kvs = some r
  | _, _, _, .empty => ⟨1, by simp [mapG]⟩
  | _, _, _, .entryNoKey => ⟨1, by simp [mapG]⟩
  | _, kvs, _, .kv d => by
    obtain ⟨n, hn⟩ := mapReps_complete d
    exact ⟨n + 1, by simp [mapG, hn kvs.length (Nat.le_refl _)]⟩
  | _, _, _, .seq d1 d2 => by
    obtain ⟨n1, h1⟩ := mapMatch_complete d1
    obtain ⟨n2, h2⟩ := mapMatch_complete d2
    refine ⟨n1 + n2 + 1, ?_⟩
    simp [mapG, mapG_le h1 (by omega : n1 ≤ n1 + n2), mapG_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, .seqFail d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [mapG, hn]⟩
  | _, _, _, .seqCut d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [mapG, hn]⟩
  | _, _, _, .altL d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [mapG, hn]⟩
  | _, _, _, .altCut d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [mapG, hn]⟩
  | _, _, _, .altR d1 d2 => by
    obtain ⟨n1, h1⟩ := mapMatch_complete d1
    obtain ⟨n2, h2⟩ := mapMatch_complete d2
    refine ⟨n1 + n2 + 1, ?_⟩
    simp [mapG, mapG_le h1 (by omega : n1 ≤ n1 + n2), mapG_le h2 (by omega : n2 ≤ n1 + n2)]
  | _, _, _, .ref hg d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [mapG, hg, hn]⟩
  | _, _, _, .refNone hg => ⟨1, by simp [mapG, hg]⟩
  | _, kvs, _, .rep d => by
    obtain ⟨n, hn⟩ := mapGReps_complete d
    exact ⟨n + 1, by simp [mapG, hn kvs.length (Nat.le_refl _)]⟩

theorem mapGReps_complete {S : Schema} : ∀ {g lo allow kvs r}, MapGReps S g lo allow kvs r →
    ∃ n, ∀ b, kvs.length ≤ b → mapGReps (mapG S n g) (b + 1) lo allow kvs = some r
  | _, _, _, _, _, .full => ⟨0, fun _ _ => by simp [mapGReps]⟩
  | _, _, _, _, _, .stop hne d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n, fun _ _ => by simp [mapGReps, hne, hn]⟩
  | _, _, _, _, _, .cut hne d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n, fun _ _ => by simp [mapGReps, hne, hn]⟩
  | _, _, _, _, _, .empty hne d hl => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n, fun _ _ => by simp [mapGReps, hne, hn, show ¬ _ < _ from Nat.not_lt.mpr hl]⟩
  | _, _, _, _, _, .step hne d hl dr => by
    obtain ⟨n1, h1⟩ := mapMatch_complete d
    obtain ⟨n2, h2⟩ := mapGReps_complete dr
    refine ⟨n1 + n2, fun b hb => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hr := mapGReps_mono (fun _ _ hx => mapG_le hx (by omega : n2 ≤ n1 + n2)) (h2 b (by omega))
    rw [mapGReps]; simp [hne, mapG_le h1 (by omega : n1 ≤ n1 + n2), hl, hr]
end

/-! ## Consequences -/

/-- Valid data is accepted, given enough fuel. -/
theorem validate_complete {S : Schema} {v : CBOR} (h : Valid S v) :
    ∃ fuel, validate S v fuel = true := by
  obtain ⟨hk, ⟨d⟩⟩ := h
  obtain ⟨n, hn⟩ := matches_complete d
  exact ⟨n, by simp [validate, checkRoot, hk, hn]⟩

/-- The validator decides the semantics. -/
theorem valid_iff_validate {S : Schema} {v : CBOR} :
    Valid S v ↔ ∃ fuel, validate S v fuel = true :=
  ⟨validate_complete, fun ⟨_, h⟩ => validate_sound h⟩

/-- Matching is deterministic: an item matches a type with one outcome at most. -/
theorem matches_deterministic {S : Schema} {t : Ty} {v : CBOR} {b₁ b₂ : Bool}
    (h₁ : Matches S t v b₁) (h₂ : Matches S t v b₂) : b₁ = b₂ := by
  obtain ⟨n₁, e₁⟩ := matches_complete h₁
  obtain ⟨n₂, e₂⟩ := matches_complete h₂
  have := checkTy_le e₁ (Nat.le_add_right n₁ n₂)
  have := checkTy_le e₂ (Nat.le_add_left n₂ n₁)
  simp_all

/-- A refused value is not valid: either a map in it has a key twice, or the
validator's `false` is a derivation of `false` (soundness), and a value has only
one outcome (determinism). -/
theorem not_valid_of_refused {S : Schema} {fuel : Nat} {v : CBOR}
    (h : checkRoot S fuel v = some false) : ¬ Valid S v := by
  rintro ⟨hk, ⟨d⟩⟩
  simp only [checkRoot, hk, ite_true] at h
  have := matches_deterministic d ((sound S fuel).1 _ _ _ h)
  simp at this

end Cwtch
