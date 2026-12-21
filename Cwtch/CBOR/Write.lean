import Cwtch.CBOR.Profile

/-!
# Writing data in a profile

`Profile.write P v` chooses an encoding of `v` that keeps the rules of `P`
(ADR 0010): `writeWith`, with definite lengths and shortest arguments, which
every profile allows; floats in the narrowest width that holds them, if `P`
asks for that; and map entries sorted by their keys' encodings, if `P` asks
for an order.

* `meets_write`: the encoding keeps every rule of `P` but two. Distinct keys
  depend on the data, not the encoding. Narrowing a float converts its bit
  pattern (`FloatWidth.convert`), which the tests check for every half and
  for single and double examples, but which isn't proved; `meets` checks it.
* `meets_preferred`: so the encoding `preferred` chooses, which is `write`
  without an order or narrower floats, has definite lengths and shortest
  arguments. It writes the data unchanged (`forget_preferred`). Otherwise the
  data changes as the profile says: sorting reorders a map's entries, and
  narrowing changes a float's width (not its value). Since map matching
  follows the map's order (ADR 0004), a sorted map may not match where the
  original did, so writers check again.
-/

namespace Cwtch.CBOR

/-- An encoding of `v` that keeps the rules of `P`, but for distinct keys. -/
def Profile.write (P : Profile) : CBOR → Encoded := writeWith P.keyOrder P.shortestFloats

/-! ## Sorted -/

theorem lexLe_total : ∀ a b : List UInt8, (lexLe a b || lexLe b a) = true
  | [], _ => by simp [lexLe]
  | _ :: _, [] => by simp [lexLe]
  | a :: as, b :: bs => by
    have ih := lexLe_total as bs
    simp only [lexLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
    · left; left; exact UInt8.lt_iff_toNat_lt.mpr h
    · have : a = b := UInt8.toNat_inj.mp h
      subst this
      rcases ih with h' | h' <;> simp_all
    · right; left; exact UInt8.lt_iff_toNat_lt.mpr h

theorem lexLe_trans : ∀ a b c : List UInt8, lexLe a b = true → lexLe b c = true → lexLe a c = true
  | [], _, _, _, _ => by simp [lexLe]
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      UInt8.lt_iff_toNat_lt] at *
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, lexLe_trans as bs cs h1 h2⟩

theorem KeyOrder.le_total (o : KeyOrder) (a b : List UInt8) : (o.le a b || o.le b a) = true := by
  cases o with
  | any => simp [le]
  | bytewise => exact lexLe_total a b
  | lengthFirst =>
    have := lexLe_total a b
    simp only [le, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    rcases Nat.lt_trichotomy a.length b.length with h | h | h
    · left; left; exact h
    · rcases this with h' | h'
      · left; right; exact ⟨h, h'⟩
      · right; right; exact ⟨h.symm, h'⟩
    · right; left; exact h

theorem KeyOrder.le_trans (o : KeyOrder) (a b c : List UInt8) :
    o.le a b = true → o.le b c = true → o.le a c = true := by
  cases o with
  | any => simp [le]
  | bytewise => exact lexLe_trans a b c
  | lengthFirst =>
    simp only [le, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro h1 h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨e1.trans e2, lexLe_trans a b c h1 h2⟩

theorem KeyOrder.sorted_of_pairwise (o : KeyOrder) :
    ∀ l : List (List UInt8), l.Pairwise (fun a b => o.le a b = true) → o.sorted l = true
  | [], _ | [_], _ => rfl
  | a :: b :: rest, h => by
    have h' := List.pairwise_cons.mp h
    simp only [sorted, Bool.and_eq_true]
    exact ⟨h'.1 b (by simp), sorted_of_pairwise o (b :: rest) h'.2⟩

theorem KeyOrder.sortBy_perm (o : KeyOrder) (kvs : List (Encoded × Encoded)) :
    (o.sortBy kvs).Perm kvs := by
  have h := List.mergeSort_perm (kvs.map fun kv => (kv.1.serialize, kv)) (fun a b => o.le a.1 b.1)
  have h2 := h.map (·.2)
  rw [List.map_map] at h2
  simpa [sortBy, Function.comp_def] using h2

theorem KeyOrder.sorted_sortBy (o : KeyOrder) (kvs : List (Encoded × Encoded)) :
    o.sorted ((o.sortBy kvs).map (·.1.serialize)) = true := by
  apply sorted_of_pairwise
  simp only [sortBy, List.map_map]
  have hp := List.pairwise_mergeSort (le := fun a b : List UInt8 × (Encoded × Encoded) => o.le a.1 b.1)
    (fun a b c => o.le_trans a.1 b.1 c.1) (fun a b => o.le_total a.1 b.1)
    (kvs.map fun kv => (kv.1.serialize, kv))
  have hk : ∀ x ∈ (kvs.map fun kv => (kv.1.serialize, kv)).mergeSort (fun a b => o.le a.1 b.1),
      x.1 = x.2.1.serialize := by
    intro x hx
    have := (List.mergeSort_perm _ _).mem_iff.mp hx
    simp only [List.mem_map] at this
    obtain ⟨kv, _, rfl⟩ := this
    rfl
  rw [List.pairwise_map]
  exact hp.imp_of_mem fun ha hb h => by
    simp only [Function.comp_apply]; rw [← hk _ ha, ← hk _ hb]; exact h

theorem KeyOrder.sortEntries_perm (o : KeyOrder) (kvs : List (Encoded × Encoded)) :
    (o.sortEntries kvs).Perm kvs := by
  cases o <;> simp only [sortEntries] <;> first | exact List.Perm.refl _ | exact sortBy_perm _ kvs

theorem KeyOrder.sorted_sortEntries (o : KeyOrder) (kvs : List (Encoded × Encoded)) :
    o.sorted ((o.sortEntries kvs).map (·.1.serialize)) = true := by
  cases o <;> simp only [sortEntries] <;> first | simp | exact sorted_sortBy _ kvs

/-! ## What `write` keeps -/

theorem meetsPairs_eq_all (P : Profile) :
    ∀ kvs : List (Encoded × Encoded), meetsPairs P kvs = kvs.all fun kv => meets P kv.1 && meets P kv.2
  | [] => rfl
  | (k, v) :: kvs => by simp [meetsPairs, meetsPairs_eq_all P kvs, Bool.and_assoc]

mutual
/-- `writeWith o narrow` keeps every rule but distinct keys and narrower
floats, with keys in the order `o`. -/
theorem meets_writeWith (P : Profile) (narrow : Bool) : ∀ v : CBOR,
    meets { P with distinctKeys := false, shortestFloats := false } (writeWith P.keyOrder narrow v) = true
  | .uint _ | .nint _ | .bytes _ | .text _ | .bool _ | .null | .undefined | .simple _ => by
    simp [writeWith, meets, Profile.argOk, Profile.strOk, Str.preferred, utf8Size, length_utf8]
  | .float w bits => by
    simp only [writeWith]; split <;> simp [meets, Profile.floatOk]
  | .array xs => by
    simp [writeWith, meets, Profile.lenOk, Profile.argOk, length_writeWithList,
      meetsList_writeWithList P narrow xs]
  | .map kvs => by
    have hp := KeyOrder.sortEntries_perm P.keyOrder (writeWithPairs P.keyOrder narrow kvs)
    have hm := meetsPairs_writeWithPairs P narrow kvs
    rw [meetsPairs_eq_all, List.all_eq_true] at hm
    simp only [writeWith, meets, Profile.lenOk, Profile.argOk, Profile.keysOk,
      KeyOrder.sorted_sortEntries, meetsPairs_eq_all, hp.length_eq, length_writeWithPairs,
      Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨by simp, by simp⟩, fun kv hkv => by simpa using hm kv (hp.mem_iff.mp hkv)⟩
  | .tag t v => by simp [writeWith, meets, Profile.argOk, meets_writeWith P narrow v]

theorem meetsList_writeWithList (P : Profile) (narrow : Bool) : ∀ xs : List CBOR,
    meetsList { P with distinctKeys := false, shortestFloats := false }
      (writeWithList P.keyOrder narrow xs) = true
  | [] => rfl
  | x :: xs => by
    simp [writeWithList, meetsList, meets_writeWith P narrow x, meetsList_writeWithList P narrow xs]

theorem meetsPairs_writeWithPairs (P : Profile) (narrow : Bool) : ∀ kvs : List (CBOR × CBOR),
    meetsPairs { P with distinctKeys := false, shortestFloats := false }
      (writeWithPairs P.keyOrder narrow kvs) = true
  | [] => rfl
  | (k, v) :: kvs => by
    simp [writeWithPairs, meetsPairs, meets_writeWith P narrow k, meets_writeWith P narrow v,
      meetsPairs_writeWithPairs P narrow kvs]
end

/-- `write` keeps every rule of `P` but distinct keys and narrower floats. -/
theorem meets_write (P : Profile) (v : CBOR) :
    meets { P with distinctKeys := false, shortestFloats := false } (P.write v) = true :=
  meets_writeWith P P.shortestFloats v

/-- `preferred` writes definite lengths and shortest arguments. It keeps the
width of floats, so it meets `Profile.preferred` only where those are already
the narrowest. -/
theorem meets_preferred (v : CBOR) :
    meets { definite := true, shortestArgs := true } (preferred v) = true :=
  meets_writeWith { definite := true, shortestArgs := true } false v

/-- With no key order and no narrowing of floats, `write` is `preferred`: the
data is written as it is. -/
theorem write_eq_preferred (P : Profile) (ho : P.keyOrder = .any) (hf : P.shortestFloats = false) :
    P.write = preferred := by
  simp [Profile.write, preferred, ho, hf]

end Cwtch.CBOR
