import Cwtch.CBOR.DecodeList

/-!
# Decoding CBOR from a byte array

The decoder that runs (ADR 0003): `Decode` (Cwtch.CBOR.DecodeList) read
again, from a `ByteArray` and an offset instead of a list of bytes, so the
input isn't copied, and with the loops over the entries of an array or a map
and the chunks of a string written with an accumulator, so they take no
stack: nesting, bounded by `maxDepth`, is the only recursion that does.

`decodeEncodedBytes_eq` proves it gives what `decodeEncodedList` gives on the
input's bytes, and `@[csimp]` puts it in place of `decodeEncodedList` in
compiled code. Each function `f` here is proved to agree with `Decode.f`
when the list given to `Decode.f` is the input from the offset on (`rest`).
-/

namespace Cwtch.CBOR

namespace DecodeBytes

/-- Why decoding failed, and the offset where it did. -/
structure Failure where
  pos : Nat
  msg : String

section
variable (b : ByteArray)

def fail {α : Type} (pos : Nat) (msg : String) : Except Failure α := .error ⟨pos, msg⟩

/-- `k` bytes from offset `p`, most significant first, after `acc`. -/
def readBE : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, acc, p => some (acc, p)
  | k + 1, acc, p => match b[p]? with
    | some x => readBE k (acc * 256 + x.toNat) (p + 1)
    | none => none

/-- As `Decode.argument`. -/
def argument (start ai p : Nat) : Except Failure (Option (ArgWidth × Nat) × Nat) :=
  if ai < 24 then .ok (some (.imm, ai), p)
  else if ai = 31 then .ok (none, p)
  else match Decode.argWidth ai with
    | none => fail start s!"additional information {ai} is reserved"
    | some w => match readBE b w.bytes 0 p with
      | some (n, q) => .ok (some (w, n), q)
      | none => fail b.size "the input ends in the middle of an item"

/-- The `n` bytes from offset `p`, before `acc`. -/
def slice (p : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | n + 1, acc => slice p n (b[p + n]! :: acc)

end

/-- How the content of a string is read from the input: `Decode.Content`
from the `n` bytes at offset `p`. -/
class Content (α : Type) [Decode.Content α] where
  read : ByteArray → Nat → Nat → Option α
  read_eq : ∀ b p n, n ≤ b.size - p →
    read b p n = Decode.Content.read ((b.data.toList.drop p).take n)

theorem slice_eq (b : ByteArray) (p : Nat) :
    ∀ n acc, n ≤ b.size - p → slice b p n acc = (b.data.toList.drop p).take n ++ acc
  | 0, acc, _ => by simp [slice]
  | n + 1, acc, h => by
    rw [slice, slice_eq b p n _ (by omega)]
    have hl : p + n < b.data.toList.length := by simp; omega
    rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hl]
    simp [getElem!_pos b (p + n) (by omega), ByteArray.getElem_eq_getElem_data]

instance : Content (List UInt8) where
  read b p n := some (slice b p n [])
  read_eq b p n h := by simp [slice_eq b p n [] h, Decode.Content.read]

instance : Content String where
  read b p n := String.fromUTF8? (b.extract p (p + n))
  read_eq b p n _ := by
    simp only [Decode.Content.read]
    congr 1
    ext1
    simp [← Array.toList_inj, List.extract]

section
variable (b : ByteArray)

/-- As `Decode.chunk`. -/
def chunk {α : Type} [Decode.Content α] [Content α] (start : Nat) (w : ArgWidth) (n p : Nat) :
    Except Failure (Chunk α × Nat) :=
  if n ≤ b.size - p then
    match Content.read b p n with
    | some a => .ok (⟨w, a⟩, p + n)
    | none => fail start "a text string must be valid UTF-8"
  else fail p s!"a string of {n} bytes runs past the end of the input"

/-- As `Decode.chunks`, after the chunks `acc`. -/
def chunks {α : Type} [Decode.Content α] [Content α] (mt : Nat) :
    Nat → Nat → Array (Chunk α) → Except Failure (List (Chunk α) × Nat)
  | 0, p, _ => fail p "an indefinite-length string has no break"
  | budget + 1, p, acc => match b[p]? with
    | none => fail b.size "an indefinite-length string has no break"
    | some x =>
      if x = 0xff then .ok (acc.toList, p + 1)
      else if (x >>> 5).toNat ≠ mt then
        fail p "a chunk of an indefinite-length string must be a definite-length string of the same type"
      else match argument b p (x &&& 31).toNat (p + 1) with
        | .error e => .error e
        | .ok (some (w, n), q) => match chunk b p w n q with
          | .error e => .error e
          | .ok (c, q) => chunks mt budget q (acc.push c)
        | .ok (none, _) =>
          fail p "a chunk of an indefinite-length string must be a definite-length string of the same type"

/-- As `Decode.str`. -/
def str {α : Type} [Decode.Content α] [Content α] (mt budget start : Nat) :
    Option (ArgWidth × Nat) → Nat → Except Failure (Str α × Nat)
  | some (w, n), p => match chunk b start w n p with
    | .error e => .error e
    | .ok (c, q) => .ok (.definite c, q)
  | none, p => match chunks b mt budget p #[] with
    | .error e => .error e
    | .ok (cs, q) => .ok (.indefinite cs, q)

/-- As `Decode.simple0`. -/
def simple0 (start ai p : Nat) : Except Failure (Encoded × Nat) :=
  if ai < 20 then .ok (.simple ai, p) else fail start s!"the additional information {ai} is reserved"

/-- As `Decode.simple1`. -/
def simple1 (start p : Nat) : Except Failure (Encoded × Nat) :=
  match b[p]? with
  | some x =>
    if x.toNat < 32 then fail start "a simple value below 32 must be in the initial byte"
    else .ok (.simple x.toNat, p + 1)
  | none => fail b.size "the input ends in the middle of an item"

/-- As `Decode.float`. -/
def float (w : FloatWidth) (p : Nat) : Except Failure (Encoded × Nat) :=
  match readBE b w.bytes 0 p with
  | some (n, q) => .ok (.float w n, q)
  | none => fail b.size "the input ends in the middle of an item"

/-- As `Decode.simple`. -/
def simple (start ai p : Nat) : Except Failure (Encoded × Nat) :=
  match ai with
  | 20 => .ok (.bool false, p)
  | 21 => .ok (.bool true, p)
  | 22 => .ok (.null, p)
  | 23 => .ok (.undefined, p)
  | 25 => float b .half p
  | 26 => float b .single p
  | 27 => float b .double p
  | 24 => simple1 b start p
  | 31 => fail start "a break with no indefinite-length item to end"
  | _ => simple0 start ai p

mutual
/-- As `Decode.item`. -/
def item (budget : Nat) : Nat → Nat → Nat → Except Failure (Encoded × Nat)
  | 0, _, p => fail p Decode.outOfFuel
  | _ + 1, 0, p => fail p "items are nested too deeply"
  | fuel + 1, depth + 1, p => match b[p]? with
    | none => fail b.size "the input ends in the middle of an item"
    | some ib =>
      let mt := (ib >>> 5).toNat
      let ai := (ib &&& 31).toNat
      if mt = 7 then simple b p ai (p + 1)
      else match argument b p ai (p + 1) with
        | .error e => .error e
        | .ok (arg, q) => match mt, arg with
          | 0, some (w, n) => .ok (.uint w n, q)
          | 1, some (w, n) => .ok (.nint w n, q)
          | 2, arg => match str (α := List UInt8) b 2 budget p arg q with
            | .error e => .error e
            | .ok (s, q) => .ok (.bytes s, q)
          | 3, arg => match str (α := String) b 3 budget p arg q with
            | .error e => .error e
            | .ok (s, q) => .ok (.text s, q)
          | 4, some (w, n) => match items budget fuel depth n q #[] with
            | .error e => .error e
            | .ok (xs, q) => .ok (.array (.definite w) xs, q)
          | 4, none => match itemsUntilBreak budget fuel depth q #[] with
            | .error e => .error e
            | .ok (xs, q) => .ok (.array .indefinite xs, q)
          | 5, some (w, n) => match pairs budget fuel depth n q #[] with
            | .error e => .error e
            | .ok (kvs, q) => .ok (.map (.definite w) kvs, q)
          | 5, none => match pairsUntilBreak budget fuel depth q #[] with
            | .error e => .error e
            | .ok (kvs, q) => .ok (.map .indefinite kvs, q)
          | 6, some (w, n) => match item budget fuel depth q with
            | .error e => .error e
            | .ok (v, q) => .ok (.tag w n v, q)
          | _, none => fail p s!"major type {mt} can't have an indefinite length"
          | _, some _ => fail p s!"major type {mt} doesn't exist"

/-- As `Decode.items`, after the items `acc`. -/
def items (budget : Nat) : Nat → Nat → Nat → Nat → Array Encoded → Except Failure (List Encoded × Nat)
  | _, _, 0, p, acc => .ok (acc.toList, p)
  | 0, _, _ + 1, p, _ => fail p Decode.outOfFuel
  | fuel + 1, depth, n + 1, p, acc => match item budget fuel depth p with
    | .error e => .error e
    | .ok (x, q) => items budget fuel depth n q (acc.push x)

/-- As `Decode.pairs`, after the pairs `acc`. -/
def pairs (budget : Nat) :
    Nat → Nat → Nat → Nat → Array (Encoded × Encoded) → Except Failure (List (Encoded × Encoded) × Nat)
  | _, _, 0, p, acc => .ok (acc.toList, p)
  | 0, _, _ + 1, p, _ => fail p Decode.outOfFuel
  | fuel + 1, depth, n + 1, p, acc => match item budget fuel depth p with
    | .error e => .error e
    | .ok (k, q) => match item budget fuel depth q with
      | .error e => .error e
      | .ok (v, q) => pairs budget fuel depth n q (acc.push (k, v))

/-- As `Decode.itemsUntilBreak`, after the items `acc`. -/
def itemsUntilBreak (budget : Nat) :
    Nat → Nat → Nat → Array Encoded → Except Failure (List Encoded × Nat)
  | 0, _, p, _ => fail p Decode.outOfFuel
  | fuel + 1, depth, p, acc => match b[p]? with
    | none => fail b.size "an indefinite-length array has no break"
    | some x =>
      if x = 0xff then .ok (acc.toList, p + 1)
      else match item budget fuel depth p with
        | .error e => .error e
        | .ok (v, q) => itemsUntilBreak budget fuel depth q (acc.push v)

/-- As `Decode.pairsUntilBreak`, after the pairs `acc`. -/
def pairsUntilBreak (budget : Nat) :
    Nat → Nat → Nat → Array (Encoded × Encoded) → Except Failure (List (Encoded × Encoded) × Nat)
  | 0, _, p, _ => fail p Decode.outOfFuel
  | fuel + 1, depth, p, acc => match b[p]? with
    | none => fail b.size "an indefinite-length map has no break"
    | some x =>
      if x = 0xff then .ok (acc.toList, p + 1)
      else match item budget fuel depth p with
        | .error e => .error e
        | .ok (key, q) =>
          if b[q]? = some 0xff then fail q Decode.noValue
          else match item budget fuel depth q with
            | .error e => .error e
            | .ok (v, q) => pairsUntilBreak budget fuel depth q (acc.push (key, v))
end

end

end DecodeBytes

/-- Decode exactly one data item from `b`, with how it was written: as
`decodeEncodedList` on its bytes (`decodeEncodedBytes_eq`). -/
def decodeEncodedBytes (b : ByteArray) : Except DecodeError Encoded :=
  match DecodeBytes.item b b.size (decodeFuel b.size) maxDepth 0 with
  | .ok (v, p) =>
    if b.size ≤ p then .ok v else .error { pos := p, msg := "there are bytes after the data item" }
  | .error f => .error { pos := min f.pos b.size, msg := f.msg }


/-! ## Agreement with `Decode` -/

namespace DecodeBytes

section
variable (b : ByteArray)

/-- The input from offset `p` on. -/
abbrev rest (p : Nat) : List UInt8 := b.data.toList.drop p

/-- A result here as a result of `Decode`. -/
def lift {α : Type} : Except Failure (α × Nat) → Except Decode.Failure (α × List UInt8)
  | .ok (a, p) => .ok (a, rest b p)
  | .error f => .error ⟨rest b f.pos, f.msg⟩

variable {b}

theorem getElem?_eq (p : Nat) : b[p]? = b.data.toList[p]? := by
  simp [getElem?_def, ByteArray.getElem_eq_getElem_data]

theorem rest_of_some {p : Nat} {x : UInt8} (h : b[p]? = some x) : rest b p = x :: rest b (p + 1) := by
  rw [getElem?_eq, List.getElem?_eq_some_iff] at h
  obtain ⟨hp, rfl⟩ := h
  exact List.drop_eq_getElem_cons hp

theorem rest_of_none {p : Nat} (h : b[p]? = none) : rest b p = [] := by
  rw [getElem?_eq, List.getElem?_eq_none_iff] at h
  exact List.drop_eq_nil_of_le h

@[simp] theorem rest_size : rest b b.size = [] := by simp

theorem head_rest (p : Nat) : (rest b p).head? = b[p]? := by
  rw [getElem?_eq]; simp

@[simp] theorem lift_fail {α : Type} (p : Nat) (m : String) :
    lift b (fail p m : Except Failure (α × Nat)) = .error ⟨rest b p, m⟩ := rfl

@[simp] theorem lift_ok {α : Type} (a : α) (p : Nat) : lift b (.ok (a, p)) = .ok (a, rest b p) := rfl

theorem readBE_eq : ∀ (k acc p : Nat),
    Decode.readBE k acc (rest b p) = (readBE b k acc p).map fun r => (r.1, rest b r.2)
  | 0, acc, p => rfl
  | k + 1, acc, p => by
    cases h : b[p]? with
    | none => simp [readBE, h, rest_of_none h, Decode.readBE]
    | some x => simp [readBE, h, rest_of_some h, Decode.readBE, readBE_eq k _ (p + 1)]

theorem argument_eq {s : Nat} {start : List UInt8} (hs : rest b s = start) (ai p : Nat) :
    Decode.argument start ai (rest b p) = lift b (argument b s ai p) := by
  subst hs
  unfold Decode.argument argument
  split
  · rfl
  split
  · rfl
  rcases hw : Decode.argWidth ai with _ | w
  · rfl
  simp only [readBE_eq]
  rcases readBE b w.bytes 0 p with _ | ⟨n, q⟩ <;> simp [lift, fail, Decode.fail]

@[simp] theorem lift_error {α : Type} (f : Failure) :
    lift b (.error f : Except Failure (α × Nat)) = .error ⟨rest b f.pos, f.msg⟩ := rfl

theorem chunk_eq {α : Type} [Decode.Content α] [Content α] {s : Nat} {start : List UInt8}
    (hs : rest b s = start) (w : ArgWidth) (n p : Nat) :
    Decode.chunk (α := α) start w n (rest b p) = lift b (chunk b s w n p) := by
  subst hs
  unfold Decode.chunk chunk Decode.take
  by_cases hn : n ≤ b.size - p
  · have hl : ((rest b p).take n).length = n := by
      simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data]; omega
    simp only [hl, hn, ↓reduceIte]
    simp only [bind, Except.bind]
    rw [Content.read_eq b p n hn]
    cases Decode.Content.read (α := α) ((rest b p).take n) <;> simp [fail, Decode.fail]
  · have hl : ((rest b p).take n).length ≠ n := by
      simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data]; omega
    simp only [hl, hn, ↓reduceIte]
    rfl

/-- Prefix the list in a result with `acc`. -/
def pre {α β : Type} (acc : Array α) (r : Except Decode.Failure (List α × β)) :
    Except Decode.Failure (List α × β) :=
  (fun r => (acc.toList ++ r.1, r.2)) <$> r

@[simp] theorem pre_ok {α β : Type} (acc : Array α) (xs : List α) (r : β) :
    pre acc (.ok (xs, r)) = .ok (acc.toList ++ xs, r) := rfl

@[simp] theorem pre_error {α β : Type} (acc : Array α) (f : Decode.Failure) :
    pre acc (.error f : Except Decode.Failure (List α × β)) = .error f := rfl

theorem chunks_eq {α : Type} [Decode.Content α] [Content α] (mt : Nat) :
    ∀ budget p (acc : Array (Chunk α)),
      pre acc (Decode.chunks mt budget (rest b p)) = lift b (chunks b mt budget p acc)
  | 0, p, acc => rfl
  | budget + 1, p, acc => by
    cases h : b[p]? with
    | none => simp [chunks, h, rest_of_none h, Decode.chunks, Decode.fail, fail]
    | some x =>
      rw [rest_of_some h, chunks, Decode.chunks]
      simp only [h]
      by_cases hx : x = 0xff
      · simp [hx]
      simp only [hx, ↓reduceIte]
      by_cases hm : (x >>> 5).toNat ≠ mt
      · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte, ← rest_of_some h]; rfl
      simp only [hm, ↓reduceIte, ← rest_of_some h]
      simp only [bind, Except.bind]
      rw [argument_eq rfl]
      rcases argument b p (x &&& 31).toNat (p + 1) with e | ⟨_ | ⟨w, n⟩, q⟩
      · rfl
      · rfl
      simp only [lift_ok]
      rw [chunk_eq rfl]
      rcases chunk b p w n q with e | ⟨c, q'⟩
      · rfl
      simp only [lift_ok]
      rw [← chunks_eq mt budget q' (acc.push c)]
      rcases Decode.chunks mt budget (rest b q') with e | ⟨cs, r⟩ <;> simp

@[simp] theorem pre_empty {α β : Type} (r : Except Decode.Failure (List α × β)) : pre #[] r = r := by
  rcases r with _ | ⟨_, _⟩ <;> rfl

theorem str_eq {α : Type} [Decode.Content α] [Content α] (mt budget : Nat) {s : Nat}
    {start : List UInt8} (hs : rest b s = start) (arg : Option (ArgWidth × Nat)) (p : Nat) :
    Decode.str (α := α) mt budget start arg (rest b p) = lift b (str b mt budget s arg p) := by
  rcases arg with _ | ⟨w, n⟩
  · simp only [Decode.str, str, bind, Except.bind]
    rw [← pre_empty (Decode.chunks mt budget _), chunks_eq]
    rcases chunks b mt budget p #[] with _ | ⟨_, _⟩ <;> rfl
  · simp only [Decode.str, str, bind, Except.bind]
    rw [chunk_eq hs]
    rcases chunk b s w n p with _ | ⟨_, _⟩ <;> rfl

theorem float_eq (w : FloatWidth) (p : Nat) : Decode.float w (rest b p) = lift b (float b w p) := by
  simp only [Decode.float, float, readBE_eq]
  rcases readBE b w.bytes 0 p with _ | ⟨_, _⟩ <;> simp [fail, Decode.fail]

theorem simple_eq {s : Nat} {start : List UInt8} (hs : rest b s = start) (ai p : Nat) :
    Decode.simple start ai (rest b p) = lift b (simple b s ai p) := by
  subst hs
  unfold Decode.simple simple
  split
  all_goals first
    | rfl
    | exact float_eq _ _
    | (cases h : b[p]? with
        | none => simp [Decode.simple1, simple1, h, rest_of_none h, fail, Decode.fail]
        | some x =>
          simp only [Decode.simple1, simple1, h, rest_of_some h]
          split <;> rfl)
    | (simp only [Decode.simple0, simple0]; split <;> rfl)

mutual
theorem item_eq (budget : Nat) :
    ∀ fuel d p, Decode.item budget fuel d (rest b p) = lift b (item b budget fuel d p)
  | 0, d, p => by simp [Decode.item, item, Decode.fail, fail]
  | _ + 1, 0, p => by simp [Decode.item, item, Decode.fail, fail]
  | fuel + 1, d + 1, p => by
    cases h : b[p]? with
    | none => simp [Decode.item, item, h, rest_of_none h, Decode.fail, fail]
    | some ib =>
      rw [rest_of_some h, Decode.item, item]
      simp only [h]
      by_cases h7 : (ib >>> 5).toNat = 7
      · simp only [h7, ↓reduceIte, ← rest_of_some h]
        exact simple_eq rfl _ _
      simp only [h7, ↓reduceIte, bind, Except.bind, ← rest_of_some h]
      rw [argument_eq rfl]
      rcases argument b p (ib &&& 31).toNat (p + 1) with _ | ⟨arg, q⟩
      · rfl
      simp only [lift_ok]
      generalize (ib >>> 5).toNat = mt at h7 ⊢
      have hmt : mt = 0 ∨ mt = 1 ∨ mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6 ∨ ∃ k, mt = k + 8 := by
        rcases mt with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp_all
      have ih := item_eq budget fuel d
      have hi := items_eq budget fuel d
      have hp := pairs_eq budget fuel d
      have hib := itemsUntilBreak_eq budget fuel d
      have hpb := pairsUntilBreak_eq budget fuel d
      rcases arg with _ | ⟨w, n⟩ <;>
        rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, rfl⟩
      all_goals split <;> (try omega) <;> (try contradiction) <;> symm <;> split <;> (try omega) <;> (try contradiction) <;> symm
      all_goals (try injections) <;> (try subst_vars)
      all_goals first
        | rfl
        | (exfalso; solve_by_elim)
        | (rw [str_eq _ _ rfl] <;> symm <;> split <;> simp_all)
        | (rw [← pre_empty (Decode.items _ _ _ _ _), hi] <;> symm <;> split <;> simp_all)
        | (rw [← pre_empty (Decode.pairs _ _ _ _ _), hp] <;> symm <;> split <;> simp_all)
        | (rw [← pre_empty (Decode.itemsUntilBreak _ _ _ _), hib] <;> symm <;> split <;> simp_all)
        | (rw [← pre_empty (Decode.pairsUntilBreak _ _ _ _), hpb] <;> symm <;> split <;> simp_all)
        | (rw [ih] <;> symm <;> split <;> simp_all)

theorem items_eq (budget : Nat) : ∀ fuel d n p (acc : Array Encoded),
    pre acc (Decode.items budget fuel d n (rest b p)) = lift b (items b budget fuel d n p acc)
  | _, _, 0, p, acc => by simp [Decode.items, items]
  | 0, _, _ + 1, p, acc => by simp [Decode.items, items, Decode.fail, fail]
  | fuel + 1, d, n + 1, p, acc => by
    rw [Decode.items, items]
    simp only [bind, Except.bind]
    rw [item_eq budget fuel d p]
    rcases item b budget fuel d p with _ | ⟨x, q⟩
    · rfl
    simp only [lift_ok]
    rw [← items_eq budget fuel d n q (acc.push x)]
    rcases Decode.items budget fuel d n (rest b q) with _ | ⟨_, _⟩ <;> simp

theorem pairs_eq (budget : Nat) : ∀ fuel d n p (acc : Array (Encoded × Encoded)),
    pre acc (Decode.pairs budget fuel d n (rest b p)) = lift b (pairs b budget fuel d n p acc)
  | _, _, 0, p, acc => by simp [Decode.pairs, pairs]
  | 0, _, _ + 1, p, acc => by simp [Decode.pairs, pairs, Decode.fail, fail]
  | fuel + 1, d, n + 1, p, acc => by
    rw [Decode.pairs, pairs]
    simp only [bind, Except.bind]
    rw [item_eq budget fuel d p]
    rcases item b budget fuel d p with _ | ⟨k, q⟩
    · rfl
    simp only [lift_ok]
    rw [item_eq budget fuel d q]
    rcases item b budget fuel d q with _ | ⟨v, q⟩
    · rfl
    simp only [lift_ok]
    rw [← pairs_eq budget fuel d n q (acc.push (k, v))]
    rcases Decode.pairs budget fuel d n (rest b q) with _ | ⟨_, _⟩ <;> simp

theorem itemsUntilBreak_eq (budget : Nat) : ∀ fuel d p (acc : Array Encoded),
    pre acc (Decode.itemsUntilBreak budget fuel d (rest b p)) =
      lift b (itemsUntilBreak b budget fuel d p acc)
  | 0, _, p, acc => by simp [Decode.itemsUntilBreak, itemsUntilBreak, Decode.fail, fail]
  | fuel + 1, d, p, acc => by
    cases h : b[p]? with
    | none =>
      simp [Decode.itemsUntilBreak, itemsUntilBreak, h, rest_of_none h, Decode.fail, fail]
    | some x =>
      rw [rest_of_some h, Decode.itemsUntilBreak, itemsUntilBreak]
      simp only [h]
      by_cases hx : x = 0xff
      · simp [hx]
      simp only [hx, ↓reduceIte, bind, Except.bind, ← rest_of_some h]
      rw [item_eq budget fuel d p]
      rcases item b budget fuel d p with _ | ⟨v, q⟩
      · rfl
      simp only [lift_ok]
      rw [← itemsUntilBreak_eq budget fuel d q (acc.push v)]
      rcases Decode.itemsUntilBreak budget fuel d (rest b q) with _ | ⟨_, _⟩ <;> simp

theorem pairsUntilBreak_eq (budget : Nat) : ∀ fuel d p (acc : Array (Encoded × Encoded)),
    pre acc (Decode.pairsUntilBreak budget fuel d (rest b p)) =
      lift b (pairsUntilBreak b budget fuel d p acc)
  | 0, _, p, acc => by simp [Decode.pairsUntilBreak, pairsUntilBreak, Decode.fail, fail]
  | fuel + 1, d, p, acc => by
    cases h : b[p]? with
    | none =>
      simp [Decode.pairsUntilBreak, pairsUntilBreak, h, rest_of_none h, Decode.fail, fail]
    | some x =>
      rw [rest_of_some h, Decode.pairsUntilBreak, pairsUntilBreak]
      simp only [h]
      by_cases hx : x = 0xff
      · simp [hx]
      simp only [hx, ↓reduceIte, bind, Except.bind, ← rest_of_some h]
      rw [item_eq budget fuel d p]
      rcases item b budget fuel d p with _ | ⟨key, q⟩
      · rfl
      simp only [lift_ok, head_rest]
      by_cases hb : b[q]? = some 0xff
      · simp [hb, Decode.fail, fail]
      simp only [hb, ↓reduceIte]
      rw [item_eq budget fuel d q]
      rcases item b budget fuel d q with _ | ⟨v, q⟩
      · rfl
      simp only [lift_ok]
      rw [← pairsUntilBreak_eq budget fuel d q (acc.push (key, v))]
      rcases Decode.pairsUntilBreak budget fuel d (rest b q) with _ | ⟨_, _⟩ <;> simp
end

end
end DecodeBytes

theorem decodeEncodedBytes_eq (b : ByteArray) :
    decodeEncodedBytes b = decodeEncodedList b.data.toList := by
  have h := DecodeBytes.item_eq (b := b) b.size (decodeFuel b.size) maxDepth 0
  simp only [DecodeBytes.rest, List.drop_zero] at h
  have hl : b.data.toList.length = b.size := by simp
  unfold decodeEncodedBytes decodeEncodedList
  rw [hl, h]
  rcases DecodeBytes.item b b.size (decodeFuel b.size) maxDepth 0 with ⟨q, m⟩ | ⟨v, q⟩
  · simp [DecodeBytes.lift]; omega
  · by_cases hq : b.size ≤ q
    · simp [DecodeBytes.lift, hq, List.drop_eq_nil_of_le (show b.data.toList.length ≤ q by simpa using hq)]
    · have hne : b.data.toList.drop q ≠ [] := by simp; omega
      simp only [DecodeBytes.lift, hq, ↓reduceIte]
      simp; omega

/-- `decodeEncodedList`, run on a byte array. -/
def decodeEncodedListBytes (bs : List UInt8) : Except DecodeError Encoded :=
  decodeEncodedBytes bs.toByteArray

@[csimp] theorem decodeEncodedList_eq_bytes : @decodeEncodedList = @decodeEncodedListBytes := by
  funext bs
  rw [decodeEncodedListBytes, decodeEncodedBytes_eq, List.toList_data_toByteArray]

end Cwtch.CBOR
