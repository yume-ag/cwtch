import Cwytch.Validator

/-!
# The validator is sound

`validate S v = true → Valid S v`, for any fuel. Completeness does not hold in
general (see the note on maps in `Cwytch.Validator`), and fuel can run out.
-/

namespace Cwytch

theorem arrReps_sound {S : Schema} {t : Ty} {f : CBOR → Bool}
    (hf : ∀ x, f x = true → HasTy S t x) :
    ∀ {n xs k r}, (k, r) ∈ arrReps f n xs → ArrReps S t k xs r := by
  intro n
  induction n with
  | zero => intro xs k r h; simp [arrReps] at h; obtain ⟨rfl, rfl⟩ := h; exact .zero
  | succ n ih =>
    intro xs k r h
    simp only [arrReps, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .zero
    · cases xs with
      | nil => simp at h
      | cons x xs =>
        simp only at h
        split at h
        · simp only [List.mem_map, Prod.exists, Prod.mk.injEq] at h
          obtain ⟨k', r', hm, rfl, rfl⟩ := h
          exact .succ (hf x ‹_›) (ih hm)
        · simp at h

theorem pickAll_sound {α : Type} {f : α → Bool} :
    ∀ {xs : List α} {y ys}, (y, ys) ∈ pickAll f xs → Pick y xs ys ∧ f y = true := by
  intro xs
  induction xs with
  | nil => simp [pickAll]
  | cons x xs ih =>
    intro y ys h
    have hrest : (y, ys) ∈ (pickAll f xs).map (fun p => (p.1, x :: p.2)) →
        Pick y (x :: xs) ys ∧ f y = true := by
      intro h
      simp only [List.mem_map, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨y', ys', hm, rfl, rfl⟩ := h
      obtain ⟨hp, hy⟩ := ih hm
      exact ⟨.tail hp, hy⟩
    simp only [pickAll] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.head, ‹_›⟩
      · exact hrest h
    · exact hrest h

theorem pickFirst_sound {α : Type} {f : α → Bool} :
    ∀ {xs : List α} {y ys}, (y, ys) ∈ pickFirst f xs → Pick y xs ys ∧ f y = true := by
  intro xs
  induction xs with
  | nil => simp [pickFirst]
  | cons x xs ih =>
    intro y ys h
    simp only [pickFirst] at h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨.head, ‹_›⟩
    · simp only [List.mem_map, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨y', ys', hm, rfl, rfl⟩ := h
      obtain ⟨hp, hy⟩ := ih hm
      exact ⟨.tail hp, hy⟩

theorem mapReps_sound {S : Schema} {k v : Ty} {f : CBOR × CBOR → Bool} {first : Bool}
    (hf : ∀ p, f p = true → HasTy S k p.1 ∧ HasTy S v p.2) :
    ∀ {m kvs n r}, (n, r) ∈ mapReps f first m kvs → MapReps S k v n kvs r := by
  intro m
  induction m with
  | zero => intro kvs n r h; simp [mapReps] at h; obtain ⟨rfl, rfl⟩ := h; exact .zero
  | succ m ih =>
    intro kvs n r h
    simp only [mapReps, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .zero
    · simp only [List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨a, b, kvs', hpick, n', r', hm, rfl, rfl⟩ := h
      have ⟨hp, hfp⟩ : Pick (a, b) kvs kvs' ∧ f (a, b) = true := by
        cases first
        · exact pickAll_sound (by simpa using hpick)
        · exact pickFirst_sound (by simpa using hpick)
      obtain ⟨ha, hb⟩ := hf _ hfp
      exact .succ hp ha hb (ih hm)

theorem checkPrim_sound {S : Schema} {t : Ty} {lo hi : Nat} {v : CBOR}
    (hp : checkPrim lo hi v = true) (ht : HasTy S t v) : HasTy S (.size t lo hi) v := by
  cases v <;> simp [checkPrim] at hp
  · exact .sizeUInt ht hp.1 hp.2
  · exact .sizeBytes ht hp.1 hp.2
  · exact .sizeText ht hp.1 hp.2

theorem sound (S : Schema) : ∀ fuel,
    (∀ t v, checkTy S fuel t v = true → HasTy S t v) ∧
    (∀ g xs r, r ∈ arrG S fuel g xs → ArrG S g xs r) ∧
    (∀ g kvs r, r ∈ mapG S fuel g kvs → MapG S g kvs r) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;>
      simp [checkTy, arrG, mapG] at h
  | succ fuel ih =>
    obtain ⟨ihT, ihA, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t v h
      cases t with
      | any => exact .any
      | uint => cases v <;> simp [checkTy] at h; exact .uint
      | nint => cases v <;> simp [checkTy] at h; exact .nint
      | tstr => cases v <;> simp [checkTy] at h; exact .tstr
      | bstr => cases v <;> simp [checkTy] at h; exact .bstr
      | bool => cases v <;> simp [checkTy] at h; exact .bool
      | null => cases v <;> simp [checkTy] at h; exact .null
      | undefined => cases v <;> simp [checkTy] at h; exact .undefined
      | intLit i => simp [checkTy] at h; exact .intLit h
      | textLit s => cases v <;> simp [checkTy] at h; subst h; exact .textLit
      | bytesLit b => cases v <;> simp [checkTy] at h; subst h; exact .bytesLit
      | boolLit b => cases v <;> simp [checkTy] at h; subst h; exact .boolLit
      | range lo hi =>
        simp only [checkTy] at h
        split at h
        · simp at h; exact .range ‹_› h.1 h.2
        · simp at h
      | size t lo hi =>
        simp only [checkTy, Bool.and_eq_true] at h
        exact checkPrim_sound h.1 (ihT _ _ h.2)
      | cbor base inner seq =>
        cases v <;> simp only [checkTy, Bool.and_eq_true, Bool.false_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        split at h2
        · exact .cbor (ihT _ _ h1) ‹_› (ihT _ _ h2)
        · simp at h2
      | ref n args =>
        simp only [checkTy] at h
        split at h
        · exact .ref ‹_› (ihT _ _ h)
        · simp at h
      | param i => simp [checkTy] at h
      | alt a b =>
        simp only [checkTy, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .altL (ihT _ _ h)
        · exact .altR (ihT _ _ h)
      | array g =>
        cases v <;> simp [checkTy] at h
        exact .array (ihA _ _ _ h)
      | map g =>
        cases v <;> simp [checkTy] at h
        exact .map (ihM _ _ _ h)
      | tag n t =>
        cases v <;> simp [checkTy] at h
        obtain ⟨rfl, h⟩ := h
        exact .tag (ihT _ _ h)
    · intro g xs r h
      cases g with
      | empty => simp [arrG] at h; subst h; exact .empty
      | entry o l t =>
        simp only [arrG, List.mem_filterMap, Option.ite_none_right_eq_some,
          Option.some.injEq, Prod.exists] at h
        obtain ⟨k, r', hm, ho, rfl⟩ := h
        exact .entry (arrReps_sound (fun x hx => ihT _ _ hx) hm) ho
      | kv o key t _ =>
        simp only [arrG, List.mem_filterMap, Option.ite_none_right_eq_some,
          Option.some.injEq, Prod.exists] at h
        obtain ⟨k, r', hm, ho, rfl⟩ := h
        exact .kv (arrReps_sound (fun x hx => ihT _ _ hx) hm) ho
      | seq a b =>
        simp only [arrG, List.mem_flatMap] at h
        obtain ⟨ys, ha, hb⟩ := h
        exact .seq (ihA _ _ _ ha) (ihA _ _ _ hb)
      | alt a b =>
        simp only [arrG, List.mem_append] at h
        rcases h with h | h
        · exact .altL (ihA _ _ _ h)
        · exact .altR (ihA _ _ _ h)
      | ref n args =>
        simp only [arrG] at h
        split at h
        · exact .ref ‹_› (ihA _ _ _ h)
        · simp at h
    · intro g kvs r h
      have hf : ∀ k v, ∀ p : CBOR × CBOR,
          (checkTy S fuel k p.1 && checkTy S fuel v p.2) = true →
          HasTy S k p.1 ∧ HasTy S v p.2 := by
        intro k v p hp
        simp only [Bool.and_eq_true] at hp
        exact ⟨ihT _ _ hp.1, ihT _ _ hp.2⟩
      cases g with
      | empty => simp [mapG] at h; subst h; exact .empty
      | entry o l t =>
        cases l with
        | none => simp [mapG] at h
        | some l =>
          simp only [mapG, List.mem_filterMap, Option.ite_none_right_eq_some,
            Option.some.injEq, Prod.exists] at h
          obtain ⟨n, r', hm, ho, rfl⟩ := h
          exact .entry (mapReps_sound (hf _ _) hm) ho
      | kv o k v _ =>
        simp only [mapG, List.mem_filterMap, Option.ite_none_right_eq_some,
          Option.some.injEq, Prod.exists] at h
        obtain ⟨n, r', hm, ho, rfl⟩ := h
        exact .kv (mapReps_sound (hf _ _) hm) ho
      | seq a b =>
        simp only [mapG, List.mem_flatMap] at h
        obtain ⟨ys, ha, hb⟩ := h
        exact .seq (ihM _ _ _ ha) (ihM _ _ _ hb)
      | alt a b =>
        simp only [mapG, List.mem_append] at h
        rcases h with h | h
        · exact .altL (ihM _ _ _ h)
        · exact .altR (ihM _ _ _ h)
      | ref n args =>
        simp only [mapG] at h
        split at h
        · exact .ref ‹_› (ihM _ _ _ h)
        · simp at h

theorem validate_sound {S : Schema} {v : CBOR} {fuel : Nat} (h : validate S v fuel = true) :
    Valid S v := (sound S fuel).1 _ _ h

end Cwytch
