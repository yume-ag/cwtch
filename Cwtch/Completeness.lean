import Cwtch.Soundness

/-!
# The validator is complete

Every outcome of the semantics is what the validator computes, given enough
fuel. With `Cwtch.Soundness`, the validator decides the semantics:
`Valid S v ↔ ∃ fuel, validate S v fuel = true`. It follows that the semantics
is deterministic: an item matches a type with at most one outcome.
-/

namespace Cwtch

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
  | _, _, _, .altL d | _, _, _, .andL d => by
    obtain ⟨n, hn⟩ := matches_complete d
    exact ⟨n + 1, by simp [checkTy, hn]⟩
  | _, _, _, .altR d1 d2 | _, _, _, .and d1 d2 => by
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
  | _, _, _, .entry d | _, _, _, .kv d => by
    obtain ⟨n, hn⟩ := arrReps_complete d
    exact ⟨n + 1, by simp [arrG, hn]⟩
  | _, _, _, .seqFail d | _, _, _, .altL d => by
    obtain ⟨n, hn⟩ := arrMatch_complete d
    exact ⟨n + 1, by simp [arrG, hn]⟩
  | _, _, _, .seq d1 d2 | _, _, _, .altR d1 d2 => by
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
  | _, _, _, _, _, .hit dk dv | _, _, _, _, _, .cut dk dv => by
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
  | _, _, _, _, _, _, .stop hne dp | _, _, _, _, _, _, .cut hne dp => by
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
  | _, _, _, .seqFail d | _, _, _, .seqCut d | _, _, _, .altL d | _, _, _, .altCut d => by
    obtain ⟨n, hn⟩ := mapMatch_complete d
    exact ⟨n + 1, by simp [mapG, hn]⟩
  | _, _, _, .seq d1 d2 | _, _, _, .altR d1 d2 => by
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
  | _, _, _, _, _, .stop hne d | _, _, _, _, _, .cut hne d => by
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
