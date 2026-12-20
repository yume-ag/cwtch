import Cwytch.CBOR.Encode
import Cwytch.CBOR.Decode

/-!
# Decoding reads back what encoding writes

`decode_encodeBytes`: for any data item whose arguments are all below 2^64
(`encodable`) and that nests no deeper than the decoder allows (`maxDepth`),
`decode (encodeBytes v) = .ok v`.

This is about the encoder's output: definite lengths and shortest arguments.
Nothing here says what the decoder does with other encodings of an item
(indefinite lengths, longer arguments), which it also accepts.
-/

namespace Cwytch.CBOR

open Decode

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

/-- The simple values in the initial byte decode as themselves. -/
theorem simple_small (n : Nat) (h : n < 20) (start bs : List UInt8) :
    Decode.simple start n bs = .ok (.simple n, bs) := by
  unfold Decode.simple
  split <;> simp_all [Decode.simple0] <;> omega

/-! ## The head of an item -/

theorem initial_mt : ∀ mt < 8, ∀ ai < 32, ((initial mt ai) >>> 5).toNat = mt := by decide
theorem initial_ai : ∀ mt < 8, ∀ ai < 32, ((initial mt ai) &&& 31).toNat = ai := by decide

/-- The head of an item is an initial byte whose additional information
leads `argument` to read back the argument. -/
theorem head_spec (mt n : Nat) (rest : List UInt8) (hn : n < 2 ^ 64) :
    ∃ ai tail, ai < 32 ∧ head mt n ++ rest = initial mt ai :: tail ∧
      ∀ start, argument start ai tail = .ok (some n, rest) := by
  unfold head
  split
  · exact ⟨n, rest, by omega, rfl, fun _ => by simp [argument, *]⟩
  split
  · exact ⟨24, beBytes 1 n ++ rest, by omega, rfl, fun _ => by
      simp [argument, argWidth, readBE_beBytes, Nat.mod_eq_of_lt, *]⟩
  split
  · exact ⟨25, beBytes 2 n ++ rest, by omega, rfl, fun _ => by
      simp [argument, argWidth, readBE_beBytes, Nat.mod_eq_of_lt, *]⟩
  split
  · exact ⟨26, beBytes 4 n ++ rest, by omega, rfl, fun _ => by
      simp [argument, argWidth, readBE_beBytes, Nat.mod_eq_of_lt, *]⟩
  · exact ⟨27, beBytes 8 n ++ rest, by omega, rfl, fun _ => by
      simp [argument, argWidth, readBE_beBytes, Nat.mod_eq_of_lt, *]⟩

/-! ## Items -/

theorem one_le_depth (v : CBOR) : 1 ≤ depth v := by
  cases v <;> simp [depth]

/-- Rewrite the head of an item of major type `mt` and argument `n` into the
initial byte the decoder looks at, and the argument it then reads. -/
macro "head_step" mt:num n:term "," rest:term "," he:term : tactic =>
  `(tactic| (
    obtain ⟨ai, tail, hai, heq, harg⟩ := head_spec $mt $n $rest $he
    simp only [heq, item]
    simp [initial_mt $mt (by decide) ai hai, initial_ai $mt (by decide) ai hai, harg,
      bind, Except.bind]))

mutual
theorem item_encode (budget : Nat) : ∀ (v : CBOR) (d : Nat) (rest : List UInt8),
    encodable v = true → depth v ≤ d → item budget d (encode v ++ rest) = .ok (v, rest)
  | v, 0, _, _, hd => absurd hd (by have := one_le_depth v; omega)
  | .uint n, _ + 1, rest, he, _ => by
    simp only [encodable, decide_eq_true_eq] at he
    simp only [encode]
    head_step 0 n, rest, he
  | .nint n, _ + 1, rest, he, _ => by
    simp only [encodable, decide_eq_true_eq] at he
    simp only [encode]
    head_step 1 n, rest, he
  | .bytes b, _ + 1, rest, he, _ => by
    simp only [encodable, decide_eq_true_eq] at he
    simp only [encode, List.append_assoc]
    head_step 2 b.length, b ++ rest, he
    simp [take]
  | .text s, _ + 1, rest, he, _ => by
    simp only [encodable, decide_eq_true_eq] at he
    simp only [encode, List.append_assoc]
    head_step 3 s.toUTF8.size, s.toUTF8.data.toList ++ rest, he
    simp only [take, Decode.text]
    simp
    rw [show ({ data := s.toByteArray.data } : ByteArray) = s.toUTF8 from rfl, fromUTF8?_toUTF8]
  | .array xs, d + 1, rest, he, hd => by
    simp only [encodable, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [depth] at hd
    simp only [encode, List.append_assoc]
    head_step 4 xs.length, encodeList xs ++ rest, he.1
    simp [items_encode budget xs d rest he.2 (by omega)]
  | .map kvs, d + 1, rest, he, hd => by
    simp only [encodable, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [depth] at hd
    simp only [encode, List.append_assoc]
    head_step 5 kvs.length, encodePairs kvs ++ rest, he.1
    simp [pairs_encode budget kvs d rest he.2 (by omega)]
  | .tag t v, d + 1, rest, he, hd => by
    simp only [encodable, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [depth] at hd
    simp only [encode, List.append_assoc]
    head_step 6 t, encode v ++ rest, he.1
    simp [item_encode budget v d rest he.2 (by omega)]
  | .float w bits, _ + 1, rest, he, _ => by
    simp only [encodable, decide_eq_true_eq] at he
    cases w <;> simp_all [encode, item, Decode.simple, initial, FloatWidth.ai, FloatWidth.bytes,
      readBE_beBytes, Nat.mod_eq_of_lt]
  | .bool false, _ + 1, rest, _, _ => by simp [encode, item, Decode.simple]
  | .bool true, _ + 1, rest, _, _ => by simp [encode, item, Decode.simple]
  | .null, _ + 1, rest, _, _ => by simp [encode, item, Decode.simple]
  | .undefined, _ + 1, rest, _, _ => by simp [encode, item, Decode.simple]
  | .simple n, _ + 1, rest, he, _ => by
    simp only [encodable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with h | ⟨h1, h2⟩
    · have : n < 24 := by omega
      simp only [encode, this, ite_true, List.cons_append, List.nil_append, item,
        initial_mt 7 (by decide) n (by omega), initial_ai 7 (by decide) n (by omega), ite_true]
      exact simple_small n h _ _
    · have : ¬ n < 24 := by omega
      have hb : n.toUInt8.toNat = n := by simp [Nat.mod_eq_of_lt h2]
      simp [encode, this, item, Decode.simple, Decode.simple1, hb, show ¬ n < 32 from by omega]

theorem items_encode (budget : Nat) : ∀ (xs : List CBOR) (d : Nat) (rest : List UInt8),
    encodableList xs = true → depthList xs ≤ d →
      items budget d xs.length (encodeList xs ++ rest) = .ok (xs, rest)
  | [], _, rest, _, _ => by simp [items, encodeList]
  | x :: xs, d, rest, he, hd => by
    simp only [encodableList, Bool.and_eq_true] at he
    simp only [depthList] at hd
    simp only [encodeList, List.append_assoc, List.length_cons, items]
    simp [item_encode budget x d _ he.1 (by omega), items_encode budget xs d rest he.2 (by omega),
      bind, Except.bind]

theorem pairs_encode (budget : Nat) : ∀ (kvs : List (CBOR × CBOR)) (d : Nat) (rest : List UInt8),
    encodablePairs kvs = true → depthPairs kvs ≤ d →
      pairs budget d kvs.length (encodePairs kvs ++ rest) = .ok (kvs, rest)
  | [], _, rest, _, _ => by simp [pairs, encodePairs]
  | (k, v) :: kvs, d, rest, he, hd => by
    simp only [encodablePairs, Bool.and_eq_true] at he
    simp only [depthPairs] at hd
    simp only [encodePairs, List.append_assoc, List.length_cons, pairs]
    simp [item_encode budget k d _ he.1.1 (by omega), item_encode budget v d _ he.1.2 (by omega),
      pairs_encode budget kvs d rest he.2 (by omega), bind, Except.bind]
end

/-! ## The round trip -/

theorem decodeList_encode (v : CBOR) (he : encodable v = true) (hd : depth v ≤ maxDepth) :
    decodeList (encode v) = .ok v := by
  have h := item_encode (encode v).length v maxDepth [] he hd
  simp only [List.append_nil] at h
  simp [decodeList, h]

/-- Decoding reads back what encoding writes. -/
theorem decode_encodeBytes (v : CBOR) (he : encodable v = true) (hd : depth v ≤ maxDepth) :
    decode (encodeBytes v) = .ok v := by
  simpa [decode, encodeBytes] using decodeList_encode v he hd

end Cwytch.CBOR
