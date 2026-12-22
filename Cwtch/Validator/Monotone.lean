import Cwtch.Validator.Basic

/-!
# More fuel gives the same outcome

An outcome the checker gives within some fuel, it gives within any more fuel.
`Cwtch.Completeness` uses this to combine the fuel of sub-derivations, and
`Cwtch.Validator.Memo` to reuse an outcome at another fuel, so it comes before
both.
-/

namespace Cwtch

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

end Cwtch
