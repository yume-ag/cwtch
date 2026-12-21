import Cwytch.CBOR.Encode
import Cwytch.CBOR.Decode

/-!
# The decoder reads exactly the encodings

Two theorems about `Decode.item` and `Encoded.serialize` (ADR 0010):

* `item_serialize`: the decoder reads every well-formed `Encoded` back from
  its bytes, whatever follows them;
* `serialize_item`: what the decoder reads is well-formed, and is written
  back as exactly the bytes it was read from.

So the well-formed encodings of a data item are exactly the `Encoded` values
that `forget` maps to it, and decoding any of them gives the item. For
`decode` and `encodeBytes` (preferred serialization) this is
`decode_encodeBytes`.
-/

namespace Cwytch.CBOR

open Decode Encoded

/-! ## Bytes -/

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  simp only [String.fromUTF8?, h, dite_true]
  rfl

theorem toNat_toUInt8 (x : Nat) : x.toUInt8.toNat = x % 256 := by simp

theorem readBE_beBytes (k acc n : Nat) (rest : List UInt8) :
    readBE k acc (beBytes k n ++ rest) = some (acc * 256 ^ k + n % 256 ^ k, rest) := by
  induction k generalizing acc with
  | zero => simp [readBE, beBytes, Nat.mod_one]
  | succ k ih =>
    simp only [beBytes, List.cons_append, readBE, ih, toNat_toUInt8, Nat.mod_mod]
    rw [Nat.mod_pow_succ]
    grind

theorem initial_mt : ∀ mt < 8, ∀ ai < 32, ((initial mt ai) >>> 5).toNat = mt := by decide
theorem initial_ai : ∀ mt < 8, ∀ ai < 32, ((initial mt ai) &&& 31).toNat = ai := by decide
theorem initial_ne_break : ∀ mt < 7, ∀ ai < 32, initial mt ai ≠ 0xff := by decide

theorem simple_ne_break : ∀ n < 20, initial 7 n ≠ 0xff := by decide

theorem ai_lt (w : ArgWidth) (n : Nat) (h : w.fits n = true) : w.ai n < 32 := by
  cases w <;> simp_all [ArgWidth.ai, ArgWidth.fits] <;> omega

/-- An argument written with a width it fits is read back. -/
theorem argument_beBytes (start : List UInt8) (w : ArgWidth) (n : Nat) (rest : List UInt8)
    (h : w.fits n = true) :
    argument start (w.ai n) (beBytes w.bytes n ++ rest) = .ok (some (w, n), rest) := by
  cases w
  · simp_all [argument, ArgWidth.ai, ArgWidth.fits, ArgWidth.bytes, beBytes]
  all_goals simp_all [argument, ArgWidth.ai, ArgWidth.fits, argWidth, readBE_beBytes, ArgWidth.bytes,
    Nat.mod_eq_of_lt]
  all_goals exact of_decide_eq_true h

/-! ## How strings are read -/

theorem read_bytes_list (b : List UInt8) : Content.read b = some b := rfl

theorem read_bytes_text (s : String) : Content.read (utf8 s) = some s := by
  show String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s
  simp only [utf8, Array.toArray_toList]
  exact fromUTF8?_toUTF8 s

theorem chunk_serialize {α : Type} [Content α] (bytes : α → List UInt8)
    (hread : ∀ a, Content.read (bytes a) = some a) (start : List UInt8) (c : Chunk α)
    (rest : List UInt8) :
    chunk start c.w (bytes c.val).length (bytes c.val ++ rest) = .ok (c, rest) := by
  simp [chunk, take, hread, bind, Except.bind]

theorem chunks_serialize {α : Type} [Content α] (bytes : α → List UInt8)
    (hread : ∀ a, Content.read (bytes a) = some a) (mt : Nat) (hmt : mt < 7) :
    ∀ (cs : List (Chunk α)) (k : Nat) (rest : List UInt8), cs.length < k →
      (Str.indefinite cs).fits bytes = true →
      chunks mt k (cs.flatMap (Str.serialize.chunk mt bytes) ++ 0xff :: rest) = .ok (cs, rest)
  | [], k + 1, rest, _, _ => by simp [chunks]
  | c :: cs, k + 1, rest, hk, hf => by
    simp only [Str.fits, Str.chunks, List.all_cons, Bool.and_eq_true] at hf
    have hai := ai_lt c.w _ hf.1
    simp only [List.flatMap_cons, Str.serialize.chunk, argHead, List.cons_append,
      List.append_assoc, chunks, initial_ne_break mt hmt _ hai, ite_false,
      initial_mt mt (by omega) _ hai, initial_ai mt (by omega) _ hai, ne_eq, not_true_eq_false,
      argument_beBytes _ _ _ _ hf.1]
    simp [bind, Except.bind, chunk_serialize bytes hread,
      chunks_serialize bytes hread mt hmt cs k rest (by simp at hk; omega)
        (by simpa [Str.fits, Str.chunks] using hf.2)]

theorem chunk_bytes (start : List UInt8) (c : Chunk (List UInt8)) (rest : List UInt8) :
    chunk start c.w c.val.length (c.val ++ rest) = .ok (c, rest) :=
  chunk_serialize id read_bytes_list start c rest

theorem chunk_text (start : List UInt8) (c : Chunk String) (rest : List UInt8) :
    chunk start c.w (utf8 c.val).length (utf8 c.val ++ rest) = .ok (c, rest) :=
  chunk_serialize utf8 read_bytes_text start c rest

/-- The simple values in the initial byte decode as themselves. -/
theorem simple_small (n : Nat) (h : n < 20) (start bs : List UInt8) :
    Decode.simple start n bs = .ok (.simple n, bs) := by
  unfold Decode.simple
  split <;> simp_all [Decode.simple0] <;> omega

/-! ## Items -/

theorem one_le_depth (v : CBOR) : 1 ≤ depth v := by
  cases v <;> simp [depth]

/-- A well-formed item's encoding starts with a byte that isn't a break. -/
theorem serialize_cons (e : Encoded) (h : e.wellFormed = true) :
    ∃ b t, e.serialize = b :: t ∧ b ≠ 0xff := by
  cases e with
  | uint w n | nint w n =>
    simp only [wellFormed] at h
    exact ⟨_, _, rfl, initial_ne_break _ (by decide) _ (ai_lt w n h)⟩
  | bytes s | text s =>
    cases s with
    | definite c =>
      simp only [wellFormed, Str.fits, Str.chunks, List.all_cons, List.all_nil, Bool.and_true] at h
      exact ⟨_, _, rfl, initial_ne_break _ (by decide) _ (ai_lt _ _ h)⟩
    | indefinite cs => exact ⟨_, _, rfl, by decide⟩
  | array len xs | map len xs =>
    cases len with
    | definite w =>
      simp only [wellFormed, Length.fits, Bool.and_eq_true] at h
      exact ⟨_, _, rfl, initial_ne_break _ (by decide) _ (ai_lt w _ h.1)⟩
    | indefinite => exact ⟨_, _, rfl, by decide⟩
  | tag w t v =>
    simp only [wellFormed, Bool.and_eq_true] at h
    exact ⟨_, _, rfl, initial_ne_break _ (by decide) _ (ai_lt w t h.1)⟩
  | float w bits => cases w <;> exact ⟨_, _, rfl, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, by decide⟩
  | null | undefined => exact ⟨_, _, rfl, by decide⟩
  | simple n =>
    simp only [wellFormed, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    simp only [serialize]
    split
    · exact ⟨_, _, rfl, simple_ne_break n (by omega)⟩
    · exact ⟨_, _, rfl, by decide⟩

theorem length_serializeList : ∀ xs : List Encoded, wellFormedList xs = true →
    xs.length ≤ (serializeList xs).length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [wellFormedList, Bool.and_eq_true] at h
    obtain ⟨b, t, he, _⟩ := serialize_cons x h.1
    have := length_serializeList xs h.2
    simp [serializeList, he]; omega

theorem length_serializePairs : ∀ kvs : List (Encoded × Encoded), wellFormedPairs kvs = true →
    kvs.length ≤ (serializePairs kvs).length
  | [], _ => by simp
  | (k, v) :: kvs, h => by
    simp only [wellFormedPairs, Bool.and_eq_true] at h
    obtain ⟨b, t, he, _⟩ := serialize_cons k h.1.1
    have := length_serializePairs kvs h.2
    simp [serializePairs, he]; omega

theorem length_flatMap_chunk {α : Type} (mt : Nat) (bytes : α → List UInt8) :
    ∀ cs : List (Chunk α), cs.length ≤ (cs.flatMap (Str.serialize.chunk mt bytes)).length
  | [] => by simp
  | c :: cs => by
    have := length_flatMap_chunk mt bytes cs
    simp only [List.flatMap_cons, List.length_append, Str.serialize.chunk, argHead, List.length_cons,
      List.length_cons] at *; omega

/-- Rewrite the head of an item into the argument the decoder reads. -/
macro "head_step" mt:num w:term "," n:term "," h:term : tactic =>
  `(tactic| (
    have hai := ai_lt $w $n $h
    simp only [item, initial_mt $mt (by decide) _ hai, initial_ai $mt (by decide) _ hai,
      argument_beBytes _ _ _ _ $h]
    simp [bind, Except.bind]))

/-- The same for an indefinite length. -/
macro "indef_step" mt:num : tactic =>
  `(tactic| (
    simp only [item, initial_mt $mt (by decide) 31 (by decide), initial_ai $mt (by decide) 31 (by decide)]
    simp [argument, bind, Except.bind]))

mutual
theorem item_serialize (budget : Nat) : ∀ (e : Encoded) (d : Nat) (rest : List UInt8),
    e.wellFormed = true → depth e.forget ≤ d → e.serialize.length ≤ budget →
      item budget d (e.serialize ++ rest) = .ok (e, rest)
  | e, 0, _, _, hd, _ => absurd hd (by have := one_le_depth e.forget; omega)
  | .uint w n, _ + 1, rest, h, _, _ => by
    simp only [wellFormed] at h
    simp only [serialize, argHead, List.cons_append]
    head_step 0 w, n, h
  | .nint w n, _ + 1, rest, h, _, _ => by
    simp only [wellFormed] at h
    simp only [serialize, argHead, List.cons_append]
    head_step 1 w, n, h
  | .bytes (.definite c), _ + 1, rest, h, _, _ => by
    simp only [wellFormed, Str.fits, Str.chunks, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [serialize, Str.serialize, Str.serialize.chunk, argHead, List.cons_append,
      List.append_assoc]
    head_step 2 c.w, _, h
    simp [chunk_bytes]
  | .bytes (.indefinite cs), d + 1, rest, h, _, hl => by
    simp only [wellFormed] at h
    simp only [serialize, Str.serialize, List.length_cons, List.length_append] at hl
    have := length_flatMap_chunk 2 id cs
    simp only [serialize, Str.serialize, List.cons_append, List.append_assoc, ]
    indef_step 2
    simp [chunks_serialize id read_bytes_list 2 (by decide) cs budget rest (by omega) h]
  | .text (.definite c), _ + 1, rest, h, _, _ => by
    simp only [wellFormed, Str.fits, Str.chunks, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [serialize, Str.serialize, Str.serialize.chunk, argHead, List.cons_append,
      List.append_assoc]
    head_step 3 c.w, _, h
    simp [chunk_text]
  | .text (.indefinite cs), d + 1, rest, h, _, hl => by
    simp only [wellFormed] at h
    simp only [serialize, Str.serialize, List.length_cons, List.length_append] at hl
    have := length_flatMap_chunk 3 utf8 cs
    simp only [serialize, Str.serialize, List.cons_append, List.append_assoc, ]
    indef_step 3
    simp [chunks_serialize utf8 read_bytes_text 3 (by decide) cs budget rest (by omega) h]
  | .array (.definite w) xs, d + 1, rest, h, hd, hl => by
    simp only [wellFormed, Length.fits, Bool.and_eq_true] at h
    simp only [forget, depth] at hd
    simp only [serialize, Length.head, Length.trailer, argHead, List.length_cons,
      List.length_append] at hl
    simp only [serialize, Length.head, Length.trailer, argHead, List.append_nil, List.cons_append,
      List.append_assoc]
    head_step 4 w, _, h.1
    simp [items_serialize budget xs d rest h.2 (by omega) (by omega)]
  | .array .indefinite xs, d + 1, rest, h, hd, hl => by
    simp only [wellFormed, Length.fits, Bool.true_and] at h
    simp only [forget, depth] at hd
    simp only [serialize, Length.head, Length.trailer, List.length_cons, List.length_append,] at hl
    have := length_serializeList xs h
    simp only [serialize, Length.head, Length.trailer, List.cons_append, List.append_assoc,
      List.nil_append]
    indef_step 4
    simp [itemsUntilBreak_serialize budget xs d budget rest h (by omega) (by omega) (by omega)]
  | .map (.definite w) kvs, d + 1, rest, h, hd, hl => by
    simp only [wellFormed, Length.fits, Bool.and_eq_true] at h
    simp only [forget, depth] at hd
    simp only [serialize, Length.head, Length.trailer, argHead, List.length_cons,
      List.length_append] at hl
    simp only [serialize, Length.head, Length.trailer, argHead, List.append_nil, List.cons_append,
      List.append_assoc]
    head_step 5 w, _, h.1
    simp [pairs_serialize budget kvs d rest h.2 (by omega) (by omega)]
  | .map .indefinite kvs, d + 1, rest, h, hd, hl => by
    simp only [wellFormed, Length.fits, Bool.true_and] at h
    simp only [forget, depth] at hd
    simp only [serialize, Length.head, Length.trailer, List.length_cons, List.length_append,] at hl
    have := length_serializePairs kvs h
    simp only [serialize, Length.head, Length.trailer, List.cons_append, List.append_assoc,
      List.nil_append]
    indef_step 5
    simp [pairsUntilBreak_serialize budget kvs d budget rest h (by omega) (by omega) (by omega)]
  | .tag w t v, d + 1, rest, h, hd, hl => by
    simp only [wellFormed, Bool.and_eq_true] at h
    simp only [forget, depth] at hd
    simp only [serialize, argHead, List.length_cons, List.length_append] at hl
    simp only [serialize, argHead, List.cons_append, List.append_assoc]
    head_step 6 w, t, h.1
    simp [item_serialize budget v d rest h.2 (by omega) (by omega)]
  | .float w bits, _ + 1, rest, h, _, _ => by
    simp only [wellFormed, decide_eq_true_eq] at h
    cases w <;> simp_all [serialize, item, Decode.simple, Decode.float, initial, FloatWidth.ai,
      FloatWidth.bytes, readBE_beBytes, Nat.mod_eq_of_lt]
  | .bool b, _ + 1, rest, _, _, _ => by cases b <;> simp [serialize, item, Decode.simple]
  | .null, _ + 1, rest, _, _, _ | .undefined, _ + 1, rest, _, _, _ => by
    simp [serialize, item, Decode.simple]
  | .simple n, _ + 1, rest, h, _, _ => by
    simp only [wellFormed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : n < 24 := by omega
      simp only [serialize, this, ite_true, List.cons_append, List.nil_append, item,
        initial_mt 7 (by decide) n (by omega), initial_ai 7 (by decide) n (by omega), ite_true]
      exact simple_small n h _ _
    · have : ¬ n < 24 := by omega
      have hb : n.toUInt8.toNat = n := by simp [Nat.mod_eq_of_lt h2]
      simp [serialize, this, item, Decode.simple, Decode.simple1, hb, show ¬ n < 32 from by omega]

theorem items_serialize (budget : Nat) : ∀ (xs : List Encoded) (d : Nat) (rest : List UInt8),
    wellFormedList xs = true → depthList (forgetList xs) ≤ d → (serializeList xs).length ≤ budget →
      items budget d xs.length (serializeList xs ++ rest) = .ok (xs, rest)
  | [], _, rest, _, _, _ => by simp [items, serializeList]
  | x :: xs, d, rest, h, hd, hl => by
    simp only [wellFormedList, Bool.and_eq_true] at h
    simp only [forgetList, depthList] at hd
    simp only [serializeList, List.length_append] at hl
    simp only [serializeList, List.append_assoc, List.length_cons, items]
    simp [item_serialize budget x d _ h.1 (by omega) (by omega),
      items_serialize budget xs d rest h.2 (by omega) (by omega), bind, Except.bind]

theorem pairs_serialize (budget : Nat) : ∀ (kvs : List (Encoded × Encoded)) (d : Nat) (rest : List UInt8),
    wellFormedPairs kvs = true → depthPairs (forgetPairs kvs) ≤ d →
      (serializePairs kvs).length ≤ budget →
      pairs budget d kvs.length (serializePairs kvs ++ rest) = .ok (kvs, rest)
  | [], _, rest, _, _, _ => by simp [pairs, serializePairs]
  | (k, v) :: kvs, d, rest, h, hd, hl => by
    simp only [wellFormedPairs, Bool.and_eq_true] at h
    simp only [forgetPairs, depthPairs] at hd
    simp only [serializePairs, List.length_append] at hl
    simp only [serializePairs, List.append_assoc, List.length_cons, pairs]
    simp [item_serialize budget k d _ h.1.1 (by omega) (by omega),
      item_serialize budget v d _ h.1.2 (by omega) (by omega),
      pairs_serialize budget kvs d rest h.2 (by omega) (by omega), bind, Except.bind]

theorem itemsUntilBreak_serialize (budget : Nat) :
    ∀ (xs : List Encoded) (d k : Nat) (rest : List UInt8),
      wellFormedList xs = true → depthList (forgetList xs) ≤ d →
      (serializeList xs).length ≤ budget → xs.length < k →
      itemsUntilBreak budget d k (serializeList xs ++ 0xff :: rest) = .ok (xs, rest)
  | _, _, 0, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, rest, _, _, _, _ => by simp [itemsUntilBreak, serializeList]
  | x :: xs, d, k + 1, rest, h, hd, hl, hk => by
    simp only [wellFormedList, Bool.and_eq_true] at h
    simp only [forgetList, depthList] at hd
    simp only [serializeList, List.length_append] at hl
    obtain ⟨b, t, he, hb⟩ := serialize_cons x h.1
    have hx := item_serialize budget x d (serializeList xs ++ 0xff :: rest) h.1 (by omega) (by omega)
    rw [he, List.cons_append] at hx
    simp only [serializeList, List.append_assoc, he, List.cons_append, itemsUntilBreak, hb, ite_false]
    simp [hx, itemsUntilBreak_serialize budget xs d k rest h.2 (by omega) (by omega)
      (by simp at hk; omega), bind, Except.bind]

theorem pairsUntilBreak_serialize (budget : Nat) :
    ∀ (kvs : List (Encoded × Encoded)) (d k : Nat) (rest : List UInt8),
      wellFormedPairs kvs = true → depthPairs (forgetPairs kvs) ≤ d →
      (serializePairs kvs).length ≤ budget → kvs.length < k →
      pairsUntilBreak budget d k (serializePairs kvs ++ 0xff :: rest) = .ok (kvs, rest)
  | _, _, 0, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, rest, _, _, _, _ => by simp [pairsUntilBreak, serializePairs]
  | (k, v) :: kvs, d, n + 1, rest, h, hd, hl, hk => by
    simp only [wellFormedPairs, Bool.and_eq_true] at h
    simp only [forgetPairs, depthPairs] at hd
    simp only [serializePairs, List.length_append] at hl
    obtain ⟨b, t, he, hb⟩ := serialize_cons k h.1.1
    have hk' := item_serialize budget k d (serialize v ++ (serializePairs kvs ++ 0xff :: rest)) h.1.1
      (by omega) (by omega)
    rw [he, List.cons_append] at hk'
    simp only [serializePairs, List.append_assoc, he, List.cons_append, pairsUntilBreak, hb, ite_false]
    simp [hk', item_serialize budget v d _ h.1.2 (by omega) (by omega),
      pairsUntilBreak_serialize budget kvs d n rest h.2 (by omega) (by omega)
        (by simp at hk; omega), bind, Except.bind]
end

/-! ## What the decoder reads is written back as it was -/

theorem byte_cases {P : UInt8 → Prop} (h : ∀ n < 256, P n.toUInt8) (b : UInt8) : P b := by
  have := h b.toNat b.toNat_lt
  simpa using this

theorem initial_split : ∀ b : UInt8, initial (b >>> 5).toNat (b &&& 31).toNat = b :=
  byte_cases (by decide +kernel)

theorem shr5_lt : ∀ b : UInt8, (b >>> 5).toNat < 8 := byte_cases (by decide +kernel)

theorem and31_lt : ∀ b : UInt8, (b &&& 31).toNat < 32 := byte_cases (by decide +kernel)

theorem beBytes_add_mul (k b x : Nat) : beBytes k (b * 256 ^ k + x) = beBytes k x := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [beBytes]
    have h1 : b * 256 ^ (k + 1) + x = (b * 256) * 256 ^ k + x := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k), Nat.mul_assoc]
    rw [h1, ih]
    congr 2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    omega

theorem readBE_inv : ∀ (k acc : Nat) (bs : List UInt8) (n : Nat) (rest : List UInt8),
    readBE k acc bs = some (n, rest) →
      ∃ v, v < 256 ^ k ∧ n = acc * 256 ^ k + v ∧ bs = beBytes k v ++ rest
  | 0, acc, bs, n, rest, h => by
    simp only [readBE, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨0, by simp, by simp [h.1], by simp [beBytes, h.2]⟩
  | k + 1, acc, [], n, rest, h => by simp [readBE] at h
  | k + 1, acc, b :: bs, n, rest, h => by
    simp only [readBE] at h
    obtain ⟨v, hv, hn, hbs⟩ := readBE_inv k _ bs n rest h
    have hb := b.toNat_lt
    refine ⟨b.toNat * 256 ^ k + v, ?_, ?_, ?_⟩
    · rw [Nat.pow_succ]
      have := Nat.mul_le_mul_right (256 ^ k) (show b.toNat + 1 ≤ 256 by omega)
      rw [Nat.add_mul] at this; omega
    · rw [hn, Nat.pow_succ, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]
    · simp only [beBytes, beBytes_add_mul, ← hbs, List.cons_append]
      congr
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hv, Nat.zero_add, Nat.mod_eq_of_lt hb]
      simp

theorem argWidth_some {ai : Nat} {w : ArgWidth} (h : argWidth ai = some w) :
    (∀ n, w.ai n = ai) ∧ ∀ n, n < 256 ^ w.bytes → w.fits n = true := by
  unfold argWidth at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [ArgWidth.ai, ArgWidth.fits, ArgWidth.bytes]
  all_goals intro n hn; exact decide_eq_true hn

theorem argument_some {start : List UInt8} {ai : Nat} {bs rest : List UInt8} {w : ArgWidth} {n : Nat}
    (h : argument start ai bs = .ok (some (w, n), rest)) :
    w.ai n = ai ∧ w.fits n = true ∧ bs = beBytes w.bytes n ++ rest := by
  unfold argument at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp_all [ArgWidth.ai, ArgWidth.fits, ArgWidth.bytes, beBytes]
  split at h
  · simp at h
  split at h
  · simp [fail] at h
  rename_i w' hw
  split at h
  · rename_i n' rest' hr
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨v, hv, rfl, rfl⟩ := readBE_inv _ _ _ _ _ hr
    simp only [Nat.zero_mul, Nat.zero_add]
    exact ⟨(argWidth_some hw).1 v, (argWidth_some hw).2 v hv, trivial⟩
  · simp [fail] at h

theorem argument_none {start : List UInt8} {ai : Nat} {bs rest : List UInt8}
    (h : argument start ai bs = .ok (none, rest)) : ai = 31 ∧ rest = bs := by
  unfold argument at h
  split at h
  · simp at h
  split at h
  · simp_all
  split at h
  · simp [fail] at h
  split at h <;> simp [fail] at h

/-- The head of an item: its initial byte and the argument after it. -/
theorem head_of_argument {start : List UInt8} {ib : UInt8} {bs rest : List UInt8} {w : ArgWidth}
    {n : Nat} (h : argument start (ib &&& 31).toNat bs = .ok (some (w, n), rest)) :
    w.fits n = true ∧ ib :: bs = argHead (ib >>> 5).toNat w n ++ rest := by
  obtain ⟨hai, hf, rfl⟩ := argument_some h
  refine ⟨hf, ?_⟩
  simp only [argHead, hai, initial_split, List.cons_append]

theorem take_inv {n : Nat} {bs c rest : List UInt8} (h : take n bs = .ok (c, rest)) :
    c.length = n ∧ bs = c ++ rest := by
  unfold take at h
  simp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp_all
  · simp [fail] at h

theorem bytes_read_list {b a : List UInt8} (h : Content.read b = some a) : a = b := by
  simp only [Content.read, Option.some.injEq] at h; exact h.symm

theorem bytes_read_text {b : List UInt8} {s : String} (h : Content.read b = some s) : utf8 s = b := by
  simp only [Content.read, String.fromUTF8?] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · simp at h

theorem chunk_inv {α : Type} [Content α] (bytes : α → List UInt8)
    (hb : ∀ b a, Content.read b = some a → bytes a = b) {start : List UInt8} {w : ArgWidth}
    {n : Nat} {bs : List UInt8} {c : Chunk α} {rest : List UInt8}
    (h : chunk start w n bs = .ok (c, rest)) :
    c.w = w ∧ (bytes c.val).length = n ∧ bs = bytes c.val ++ rest := by
  unfold chunk at h
  cases ht : take n bs with
  | error => simp [ht, bind, Except.bind] at h
  | ok p =>
    obtain ⟨b, bs'⟩ := p
    obtain ⟨hl, rfl⟩ := take_inv ht
    simp only [ht, bind, Except.bind] at h
    split at h
    · rename_i a hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hb _ _ hr, hl]
    · simp [fail] at h

theorem chunks_inv {α : Type} [Content α] (bytes : α → List UInt8)
    (hb : ∀ b a, Content.read b = some a → bytes a = b) (mt : Nat) :
    ∀ (k : Nat) (bs : List UInt8) (cs : List (Chunk α)) (rest : List UInt8),
      chunks mt k bs = .ok (cs, rest) →
      (Str.indefinite cs).fits bytes = true ∧
        bs = cs.flatMap (Str.serialize.chunk mt bytes) ++ 0xff :: rest
  | 0, bs, cs, rest, h => by simp [chunks, fail] at h
  | k + 1, [], cs, rest, h => by simp [chunks, fail] at h
  | k + 1, b :: bs, cs, rest, h => by
    unfold chunks at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp_all [Str.fits, Str.chunks]
    split at h
    · simp [fail] at h
    rename_i hmt
    cases ha : argument (b :: bs) (b &&& 31).toNat bs with
    | error => rw [ha] at h; simp [bind, Except.bind] at h
    | ok p =>
      obtain ⟨arg, bs'⟩ := p
      rw [ha] at h; simp only [bind, Except.bind] at h
      split at h
      · rename_i w n _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨hf, hhead⟩ := head_of_argument ha
        cases hc : (chunk (b :: bs) w n bs' : Except Failure (Chunk α × List UInt8)) with
        | error => simp [hc] at h
        | ok q =>
          obtain ⟨c, bs''⟩ := q
          obtain ⟨rfl, hl, rfl⟩ := chunk_inv bytes hb hc
          simp only [hc] at h
          cases hcs : (chunks mt k bs'' : Except Failure (List (Chunk α) × List UInt8)) with
          | error => simp [hcs] at h
          | ok r =>
            obtain ⟨cs', rest'⟩ := r
            simp only [hcs, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hf', rfl⟩ := chunks_inv bytes hb mt k bs'' cs' rest' hcs
            simp only [Decidable.not_not] at hmt
            refine ⟨?_, ?_⟩
            · simp_all [Str.fits, Str.chunks]
            · rw [hhead, hmt]
              simp [Str.serialize.chunk, hl]
      · simp [fail] at h

theorem float_inv {w : FloatWidth} {bs : List UInt8} {e : Encoded} {rest : List UInt8}
    (h : Decode.float w bs = .ok (e, rest)) :
    e.wellFormed = true ∧ initial 7 w.ai :: bs = e.serialize ++ rest := by
  unfold Decode.float at h
  split at h
  · rename_i n rest' hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, hv, rfl, rfl⟩ := readBE_inv _ _ _ _ _ hr
    refine ⟨?_, by simp [serialize]⟩
    simp only [wellFormed, Nat.zero_mul, Nat.zero_add, decide_eq_true_eq]
    simpa [Nat.pow_mul] using hv
  · simp [fail] at h

theorem simple_inv {start : List UInt8} {ai : Nat} {bs : List UInt8} {e : Encoded}
    {rest : List UInt8} (h : Decode.simple start ai bs = .ok (e, rest)) :
    e.wellFormed = true ∧ initial 7 ai :: bs = e.serialize ++ rest := by
  unfold Decode.simple at h
  split at h
  any_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · exact float_inv h
  · exact float_inv h
  · exact float_inv h
  · unfold simple1 at h
    split at h
    · rename_i b rest'
      split at h
      · simp [fail] at h
      · rename_i hb
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := b.toNat_lt
        refine ⟨by simp [wellFormed]; omega, ?_⟩
        simp [serialize, show ¬ b.toNat < 24 by omega]
        rfl
    · simp [fail] at h
  · simp [fail] at h
  · unfold simple0 at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i hai
      exact ⟨by simp [wellFormed, hai], by simp [serialize, show ai < 24 by omega]⟩
    · simp [fail] at h

mutual
theorem item_inv (budget : Nat) : ∀ (d : Nat) (bs : List UInt8) (e : Encoded) (rest : List UInt8),
    item budget d bs = .ok (e, rest) → e.wellFormed = true ∧ bs = e.serialize ++ rest
  | 0, bs, e, rest, h => by simp [item, fail] at h
  | d + 1, [], e, rest, h => by simp [item, fail] at h
  | d + 1, ib :: bs, e, rest, h => by
    simp only [item] at h
    split at h
    · rename_i h7
      rw [← initial_split ib, h7]
      exact simple_inv h
    cases ha : argument (ib :: bs) (ib &&& 31).toNat bs with
    | error => rw [ha] at h; simp [bind, Except.bind] at h
    | ok p =>
    obtain ⟨arg, bs'⟩ := p
    rw [ha] at h; simp only [bind, Except.bind] at h
    split at h
    -- Integers
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hmt] at hhead
      exact ⟨by simp [wellFormed, hf], by simp [serialize, hhead]⟩
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hmt] at hhead
      exact ⟨by simp [wellFormed, hf], by simp [serialize, hhead]⟩
    -- Byte strings
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      rw [hmt] at hhead
      cases hc : (chunk (ib :: bs) w n bs' : Except Failure (Chunk (List UInt8) × List UInt8)) with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨c, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, hl, rfl⟩ := chunk_inv id (fun _ _ h => bytes_read_list h) hc
        subst hw hl
        exact ⟨by simpa [wellFormed, Str.fits, Str.chunks] using hf,
          by simp [serialize, Str.serialize, Str.serialize.chunk, hhead]⟩
    · rename_i _ _ hmt
      obtain ⟨h31, rfl⟩ := argument_none ha
      have hib : ib = initial 2 31 := by rw [← initial_split ib, hmt, h31]
      cases hc : (chunks 2 budget bs' : Except Failure (List (Chunk (List UInt8)) × List UInt8)) with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨cs, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hf, rfl⟩ := chunks_inv id (fun _ _ h => bytes_read_list h) 2 _ _ _ _ hc
        exact ⟨by simpa [wellFormed] using hf, by simp [serialize, Str.serialize, hib]⟩
    -- Text strings
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      rw [hmt] at hhead
      cases hc : (chunk (ib :: bs) w n bs' : Except Failure (Chunk String × List UInt8)) with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨c, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, hl, rfl⟩ := chunk_inv utf8 (fun _ _ h => bytes_read_text h) hc
        subst hw hl
        exact ⟨by simpa [wellFormed, Str.fits, Str.chunks] using hf,
          by simp [serialize, Str.serialize, Str.serialize.chunk, hhead]⟩
    · rename_i _ _ hmt
      obtain ⟨h31, rfl⟩ := argument_none ha
      have hib : ib = initial 3 31 := by rw [← initial_split ib, hmt, h31]
      cases hc : (chunks 3 budget bs' : Except Failure (List (Chunk String) × List UInt8)) with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨cs, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hf, rfl⟩ := chunks_inv utf8 (fun _ _ h => bytes_read_text h) 3 _ _ _ _ hc
        exact ⟨by simpa [wellFormed] using hf, by simp [serialize, Str.serialize, hib]⟩
    -- Arrays
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      rw [hmt] at hhead
      cases hc : items budget d n bs' with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨xs, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hwf, rfl, rfl⟩ := items_inv budget d _ _ _ _ hc
        exact ⟨by simp [wellFormed, Length.fits, hf, hwf],
          by simp [serialize, Length.head, Length.trailer, hhead]⟩
    · rename_i _ _ hmt
      obtain ⟨h31, rfl⟩ := argument_none ha
      have hib : ib = initial 4 31 := by rw [← initial_split ib, hmt, h31]
      cases hc : itemsUntilBreak budget d budget bs' with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨xs, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hwf, rfl⟩ := itemsUntilBreak_inv budget d _ _ _ _ hc
        exact ⟨by simp [wellFormed, Length.fits, hwf],
          by simp [serialize, Length.head, Length.trailer, hib]⟩
    -- Maps
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      rw [hmt] at hhead
      cases hc : pairs budget d n bs' with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨kvs, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hwf, rfl, rfl⟩ := pairs_inv budget d _ _ _ _ hc
        exact ⟨by simp [wellFormed, Length.fits, hf, hwf],
          by simp [serialize, Length.head, Length.trailer, hhead]⟩
    · rename_i _ _ hmt
      obtain ⟨h31, rfl⟩ := argument_none ha
      have hib : ib = initial 5 31 := by rw [← initial_split ib, hmt, h31]
      cases hc : pairsUntilBreak budget d budget bs' with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨kvs, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hwf, rfl⟩ := pairsUntilBreak_inv budget d _ _ _ _ hc
        exact ⟨by simp [wellFormed, Length.fits, hwf],
          by simp [serialize, Length.head, Length.trailer, hib]⟩
    -- Tags
    · rename_i _ _ w n hmt
      obtain ⟨hf, hhead⟩ := head_of_argument ha
      rw [hmt] at hhead
      cases hc : item budget d bs' with
      | error => rw [hc] at h; simp at h
      | ok q =>
        obtain ⟨v, rest'⟩ := q
        rw [hc] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hwf, rfl⟩ := item_inv budget d _ _ _ hc
        exact ⟨by simp [wellFormed, hf, hwf], by simp [serialize, hhead]⟩
    -- No indefinite length, and no other major type
    all_goals simp [fail] at h

  termination_by d => (d, 0)

theorem items_inv (budget d : Nat) : ∀ (n : Nat) (bs : List UInt8) (xs : List Encoded) (rest : List UInt8),
    items budget d n bs = .ok (xs, rest) →
      wellFormedList xs = true ∧ xs.length = n ∧ bs = serializeList xs ++ rest
  | 0, bs, xs, rest, h => by
    simp only [items, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [wellFormedList, serializeList]
  | n + 1, bs, xs, rest, h => by
    simp only [items, bind, Except.bind] at h
    cases hx : item budget d bs with
    | error => rw [hx] at h; simp at h
    | ok q =>
      obtain ⟨x, bs'⟩ := q
      rw [hx] at h; simp only at h
      cases hxs : items budget d n bs' with
      | error => rw [hxs] at h; simp at h
      | ok r =>
        obtain ⟨xs', rest'⟩ := r
        rw [hxs] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, rfl⟩ := item_inv budget d _ _ _ hx
        obtain ⟨hws, rfl, rfl⟩ := items_inv budget d _ _ _ _ hxs
        simp [wellFormedList, serializeList, hw, hws]
  termination_by n => (d, n + 1)

theorem pairs_inv (budget d : Nat) :
    ∀ (n : Nat) (bs : List UInt8) (kvs : List (Encoded × Encoded)) (rest : List UInt8),
      pairs budget d n bs = .ok (kvs, rest) →
      wellFormedPairs kvs = true ∧ kvs.length = n ∧ bs = serializePairs kvs ++ rest
  | 0, bs, kvs, rest, h => by
    simp only [pairs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [wellFormedPairs, serializePairs]
  | n + 1, bs, kvs, rest, h => by
    simp only [pairs, bind, Except.bind] at h
    cases hk : item budget d bs with
    | error => rw [hk] at h; simp at h
    | ok q =>
      obtain ⟨k, bs'⟩ := q
      rw [hk] at h; simp only at h
      cases hv : item budget d bs' with
      | error => rw [hv] at h; simp at h
      | ok q' =>
        obtain ⟨v, bs''⟩ := q'
        rw [hv] at h; simp only at h
        cases hkvs : pairs budget d n bs'' with
        | error => rw [hkvs] at h; simp at h
        | ok r =>
          obtain ⟨kvs', rest'⟩ := r
          rw [hkvs] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hwk, rfl⟩ := item_inv budget d _ _ _ hk
          obtain ⟨hwv, rfl⟩ := item_inv budget d _ _ _ hv
          obtain ⟨hws, rfl, rfl⟩ := pairs_inv budget d _ _ _ _ hkvs
          simp [wellFormedPairs, serializePairs, hwk, hwv, hws]
  termination_by n => (d, n + 1)

theorem itemsUntilBreak_inv (budget d : Nat) :
    ∀ (k : Nat) (bs : List UInt8) (xs : List Encoded) (rest : List UInt8),
      itemsUntilBreak budget d k bs = .ok (xs, rest) →
      wellFormedList xs = true ∧ bs = serializeList xs ++ 0xff :: rest
  | 0, bs, xs, rest, h => by simp [itemsUntilBreak, fail] at h
  | k + 1, [], xs, rest, h => by simp [itemsUntilBreak, fail] at h
  | k + 1, b :: bs, xs, rest, h => by
    unfold itemsUntilBreak at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp_all [wellFormedList, serializeList]
    simp only [bind, Except.bind] at h
    cases hx : item budget d (b :: bs) with
    | error => rw [hx] at h; simp at h
    | ok q =>
      obtain ⟨x, bs'⟩ := q
      rw [hx] at h; simp only at h
      cases hxs : itemsUntilBreak budget d k bs' with
      | error => rw [hxs] at h; simp at h
      | ok r =>
        obtain ⟨xs', rest'⟩ := r
        rw [hxs] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, hb⟩ := item_inv budget d _ _ _ hx
        obtain ⟨hws, rfl⟩ := itemsUntilBreak_inv budget d _ _ _ _ hxs
        simp [wellFormedList, serializeList, hw, hws, hb]
  termination_by k => (d, k + 1)

theorem pairsUntilBreak_inv (budget d : Nat) :
    ∀ (k : Nat) (bs : List UInt8) (kvs : List (Encoded × Encoded)) (rest : List UInt8),
      pairsUntilBreak budget d k bs = .ok (kvs, rest) →
      wellFormedPairs kvs = true ∧ bs = serializePairs kvs ++ 0xff :: rest
  | 0, bs, kvs, rest, h => by simp [pairsUntilBreak, fail] at h
  | k + 1, [], kvs, rest, h => by simp [pairsUntilBreak, fail] at h
  | k + 1, b :: bs, kvs, rest, h => by
    unfold pairsUntilBreak at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp_all [wellFormedPairs, serializePairs]
    simp only [bind, Except.bind] at h
    cases hk : item budget d (b :: bs) with
    | error => rw [hk] at h; simp at h
    | ok q =>
      obtain ⟨key, bs'⟩ := q
      rw [hk] at h; simp only at h
      cases hv : item budget d bs' with
      | error => rw [hv] at h; simp at h
      | ok q' =>
        obtain ⟨v, bs''⟩ := q'
        rw [hv] at h; simp only at h
        cases hkvs : pairsUntilBreak budget d k bs'' with
        | error => rw [hkvs] at h; simp at h
        | ok r =>
          obtain ⟨kvs', rest'⟩ := r
          rw [hkvs] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hwk, hb⟩ := item_inv budget d _ _ _ hk
          obtain ⟨hwv, rfl⟩ := item_inv budget d _ _ _ hv
          obtain ⟨hws, rfl⟩ := pairsUntilBreak_inv budget d _ _ _ _ hkvs
          simp [wellFormedPairs, serializePairs, hwk, hwv, hws, hb]
  termination_by k => (d, k + 1)
end

/-! ## The round trips -/

/-- Every well-formed encoding is read back as itself. -/
theorem decodeEncodedList_serialize (e : Encoded) (hw : e.wellFormed = true)
    (hd : depth e.forget ≤ maxDepth) : decodeEncodedList e.serialize = .ok e := by
  have h := item_serialize e.serialize.length e maxDepth [] hw hd (Nat.le_refl _)
  simp only [List.append_nil] at h
  simp [decodeEncodedList, h]

/-- Whatever is read is well-formed, and is written back as the bytes it was
read from. -/
theorem serialize_decodeEncodedList {bs : List UInt8} {e : Encoded}
    (h : decodeEncodedList bs = .ok e) : e.wellFormed = true ∧ e.serialize = bs := by
  unfold decodeEncodedList at h
  split at h
  · rename_i v hi
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨hw, hbs⟩ := item_inv _ _ _ _ _ hi
    simp_all
  all_goals simp at h

/-- Decoding any well-formed encoding gives the item it encodes. -/
theorem decodeList_serialize (e : Encoded) (hw : e.wellFormed = true)
    (hd : depth e.forget ≤ maxDepth) : decodeList e.serialize = .ok e.forget := by
  simp [decodeList, decodeEncodedList_serialize e hw hd, Functor.map, Except.map]

theorem depth_forget_preferred (v : CBOR) : depth (preferred v).forget = depth v := by
  rw [forget_preferred]

/-- Decoding reads back what encoding writes. -/
theorem decode_encodeBytes (v : CBOR) (he : encodable v = true) (hd : depth v ≤ maxDepth) :
    decode (encodeBytes v) = .ok v := by
  have h := decodeList_serialize (preferred v) (by rw [wellFormed_preferred]; exact he)
    (by rw [depth_forget_preferred]; exact hd)
  rw [serialize_preferred, forget_preferred] at h
  simpa [decode, encodeBytes] using h

end Cwytch.CBOR
