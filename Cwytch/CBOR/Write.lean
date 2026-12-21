import Cwytch.CBOR.Profile

/-!
# Writing data in a profile

`Profile.write P v` chooses an encoding of `v` that keeps the rules of `P`
(ADR 0010): definite lengths and shortest arguments, which every profile
allows; floats in the narrowest width that holds them, if `P` asks for that;
and map entries sorted by their keys' encodings, if `P` asks for an order.

* `meets_write`: the encoding keeps every rule of `P` but two. Distinct keys
  depend on the data, not the encoding. Narrowing a float converts its bit
  pattern (`FloatWidth.convert`), which the tests check for every half and
  for single and double examples, but which isn't proved; `meets` checks it.
* `write_eq_preferred`: without an order or narrower floats, `write` is
  `preferred`, so the data is unchanged (`forget_preferred`). Otherwise the
  data changes as the profile says: sorting reorders a map's entries, and
  narrowing changes a float's width (not its value). Since map matching
  follows the map's order (ADR 0004), a sorted map may not match where the
  original did, so writers check again.
-/

namespace Cwytch.CBOR

/-! ## Narrowing floats -/

/-- The bit pattern, at width `w'`, of the float `w bits`, which `w'` must
hold (`FloatWidth.holds`): the same sign and value, and for a NaN the same
payload. -/
def _root_.Cwytch.FloatWidth.convert (w' w : FloatWidth) (bits : Nat) : Nat :=
  let (e, f, _) := w.layout
  let (e', f', bias') := w'.layout
  let sign := bits / 2 ^ (e + f) % 2 * 2 ^ (e' + f')
  let top := (2 ^ e' - 1) * 2 ^ f'
  match w.value bits with
  | .inf _ => sign + top
  | .nan => sign + top + (if f ≤ f' then bits % 2 ^ f * 2 ^ (f' - f) else bits % 2 ^ f / 2 ^ (f - f'))
  | .num n =>
    let m := n.s.natAbs
    if m = 0 then sign
    else
      -- m * 2^p, with m shifted to f' + 1 bits.
      let shift : Int := ((f' + 1 : Nat) : Int) - ((m.log2 + 1 : Nat) : Int)
      let m' := if 0 ≤ shift then m * 2 ^ shift.toNat else m / 2 ^ (-shift).toNat
      let biased := n.p - shift + f' + bias'
      if 1 ≤ biased then sign + biased.toNat * 2 ^ f' + (m' - 2 ^ f')
      else
        -- Subnormal: m * 2^p = k * 2^(1 - bias' - f').
        let k : Int := n.p + bias' + f' - 1
        sign + (if 0 ≤ k then m * 2 ^ k.toNat else m / 2 ^ (-k).toNat)

/-- The float `w bits` in the narrowest width that holds it. -/
def _root_.Cwytch.FloatWidth.narrowed (w : FloatWidth) (bits : Nat) : FloatWidth × Nat :=
  let to (w' : FloatWidth) : Option (FloatWidth × Nat) :=
    if w'.holds w bits then some (w', w'.convert w bits) else none
  match w with
  | .half => (w, bits)
  | .single => (to .half).getD (w, bits)
  | .double => ((to .half).orElse fun _ => to .single).getD (w, bits)

/-! ## Sorting map entries -/

/-- Entries sorted by their keys' encodings, in the order `o`. -/
def KeyOrder.sortBy (o : KeyOrder) (kvs : List (Encoded × Encoded)) : List (Encoded × Encoded) :=
  ((kvs.map fun kv => (kv.1.serialize, kv)).mergeSort fun a b => o.le a.1 b.1).map (·.2)

/-- A map's entries in the order `o`, by their keys' encodings. -/
def KeyOrder.sortEntries (o : KeyOrder) (kvs : List (Encoded × Encoded)) : List (Encoded × Encoded) :=
  match o with
  | .any => kvs
  | _ => o.sortBy kvs

/-! ## Writing -/

mutual
/-- An encoding of `v` that keeps the rules of `P`, but for distinct keys. -/
def Profile.write (P : Profile) : CBOR → Encoded
  | .uint n => .uint (.shortest n) n
  | .nint n => .nint (.shortest n) n
  | .bytes b => .bytes (.preferred id b)
  | .text s => .text (.preferred utf8 s)
  | .array xs => .array (.definite (.shortest xs.length)) (Profile.writeList P xs)
  | .map kvs => .map (.definite (.shortest kvs.length)) (P.keyOrder.sortEntries (Profile.writePairs P kvs))
  | .tag t v => .tag (.shortest t) t (Profile.write P v)
  | .float w bits => if P.shortestFloats then .float (w.narrowed bits).1 (w.narrowed bits).2 else .float w bits
  | .bool b => .bool b
  | .null => .null
  | .undefined => .undefined
  | .simple n => .simple n

def Profile.writeList (P : Profile) : List CBOR → List Encoded
  | [] => []
  | x :: xs => Profile.write P x :: Profile.writeList P xs

def Profile.writePairs (P : Profile) : List (CBOR × CBOR) → List (Encoded × Encoded)
  | [] => []
  | (k, v) :: kvs => (Profile.write P k, Profile.write P v) :: Profile.writePairs P kvs
end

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

theorem length_writeList (P : Profile) (xs : List CBOR) : (P.writeList xs).length = xs.length := by
  induction xs <;> simp_all [Profile.writeList]

theorem length_writePairs (P : Profile) (kvs : List (CBOR × CBOR)) :
    (P.writePairs kvs).length = kvs.length := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Profile.writePairs, ih]

mutual
/-- `write` keeps every rule of `P` but distinct keys and narrower floats. -/
theorem meets_write (P : Profile) : ∀ v : CBOR,
    meets { P with distinctKeys := false, shortestFloats := false } (P.write v) = true
  | .uint _ | .nint _ | .bytes _ | .text _ | .bool _ | .null | .undefined | .simple _ => by
    simp [Profile.write, meets, Profile.argOk, Profile.strOk, Str.preferred, utf8Size, length_utf8]
  | .float w bits => by
    simp only [Profile.write]; split <;> simp [meets, Profile.floatOk]
  | .array xs => by
    simp [Profile.write, meets, Profile.lenOk, Profile.argOk, length_writeList,
      meetsList_writeList P xs]
  | .map kvs => by
    have hp := KeyOrder.sortEntries_perm P.keyOrder (P.writePairs kvs)
    have hm := meetsPairs_writePairs P kvs
    rw [meetsPairs_eq_all, List.all_eq_true] at hm
    simp only [Profile.write, meets, Profile.lenOk, Profile.argOk, Profile.keysOk,
      KeyOrder.sorted_sortEntries, meetsPairs_eq_all, hp.length_eq, length_writePairs,
      Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨by simp, by simp⟩, fun kv hkv => by simpa using hm kv (hp.mem_iff.mp hkv)⟩
  | .tag t v => by simp [Profile.write, meets, Profile.argOk, meets_write P v]

theorem meetsList_writeList (P : Profile) : ∀ xs : List CBOR,
    meetsList { P with distinctKeys := false, shortestFloats := false } (P.writeList xs) = true
  | [] => rfl
  | x :: xs => by simp [Profile.writeList, meetsList, meets_write P x, meetsList_writeList P xs]

theorem meetsPairs_writePairs (P : Profile) : ∀ kvs : List (CBOR × CBOR),
    meetsPairs { P with distinctKeys := false, shortestFloats := false } (P.writePairs kvs) = true
  | [] => rfl
  | (k, v) :: kvs => by
    simp [Profile.writePairs, meetsPairs, meets_write P k, meets_write P v,
      meetsPairs_writePairs P kvs]
end

mutual
/-- With no key order and no narrowing of floats, `write` is `preferred`: the
data is written as it is. -/
theorem write_eq_preferred (P : Profile) (ho : P.keyOrder = .any) (hf : P.shortestFloats = false) :
    ∀ v : CBOR, P.write v = preferred v
  | .uint _ | .nint _ | .bytes _ | .text _ | .bool _ | .null | .undefined | .simple _ => rfl
  | .float _ _ => by simp [Profile.write, preferred, hf]
  | .array xs => by simp [Profile.write, preferred, writeList_eq P ho hf xs]
  | .map kvs => by simp [Profile.write, preferred, ho, KeyOrder.sortEntries, writePairs_eq P ho hf kvs]
  | .tag t v => by simp [Profile.write, preferred, write_eq_preferred P ho hf v]

theorem writeList_eq (P : Profile) (ho : P.keyOrder = .any) (hf : P.shortestFloats = false) :
    ∀ xs : List CBOR, P.writeList xs = preferredList xs
  | [] => rfl
  | x :: xs => by simp [Profile.writeList, preferredList, write_eq_preferred P ho hf x,
      writeList_eq P ho hf xs]

theorem writePairs_eq (P : Profile) (ho : P.keyOrder = .any) (hf : P.shortestFloats = false) :
    ∀ kvs : List (CBOR × CBOR), P.writePairs kvs = preferredPairs kvs
  | [] => rfl
  | (k, v) :: kvs => by simp [Profile.writePairs, preferredPairs, write_eq_preferred P ho hf k,
      write_eq_preferred P ho hf v, writePairs_eq P ho hf kvs]
end

end Cwytch.CBOR
