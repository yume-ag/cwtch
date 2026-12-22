import Cwtch.Validator.Monotone
import Std.Data.HashSet

/-!
# Remembering checks of recursive types

An ordered choice whose alternatives begin with the same recursive part
checks that part once per alternative, so without help the work can double
with each level of nesting in the data (ADR 0012). The checker here remembers,
within one validation, the outcome of checking a type against a data item,
and reuses it. Compiled code runs it in place of `checkTy`, through
`@[csimp]`, proved equal (ADR 0003).

* **Which checks.** Those of types that reach a rule on a cycle of the
  schema's references (`recNames`, worked out once per schema), at the points
  where a check meets a data item: an array item, a map key or value, a tag's
  content, embedded CBOR. Other types are checked by `checkTyN`, without the
  table.
* **The key** is the type, after substitution, and the item's number. Items
  are numbered once, in one pass (`number`): `NCBOR` is `CBOR` with a number
  on each item, and the item itself (`forget`), so that numbering costs one
  walk and taking the item back costs nothing.
* **Embedded CBOR.** The content of a `.cbor` or `.cborseq` byte string is
  decoded during matching. It is numbered when decoded, and checked with a
  table of its own.
* **Fuel.** An outcome is reused only at fuel at least what it needs. The
  checker keeps track of the fuel each outcome needs (as the least fuel left,
  `slack`, over what it did), and monotonicity (`Cwtch.Validator.Monotone`)
  makes the outcome the reference's at any more fuel. Running out of fuel is
  never remembered.
-/

namespace Cwtch

/-! ## Comparing types

`Ty.beq` compares types structurally. Only one direction is needed: when it
says two types are equal, they are (`Ty.beq_sound`). Types holding a data
item (`.eq` and `.ne` values) are never equal to anything here, which only
means their checks are not reused. -/

mutual
def Ty.beq : Ty → Ty → Bool
  | .any, .any => true
  | .simpleIn a b, .simpleIn c d => a == c && b == d
  | .nothing a, .nothing b => a == b
  | .uint, .uint | .nint, .nint | .tstr, .tstr | .bstr, .bstr | .bool, .bool | .null, .null
  | .undefined, .undefined => true
  | .intLit a, .intLit b => a == b
  | .textLit a, .textLit b => a == b
  | .bytesLit a, .bytesLit b => a == b
  | .boolLit a, .boolLit b => a == b
  | .rangeOf a b i, .rangeOf c d j => Ty.beq a c && Ty.beq b d && i == j
  | .sizeIn a b, .sizeIn c d => a == c && b == d
  | .cborOf a s, .cborOf b t => Ty.beq a b && s == t
  | .ref n as, .ref m bs => n == m && Ty.beqList as bs
  | .param i, .param j => i == j
  | .alt a b, .alt c d => Ty.beq a c && Ty.beq b d
  | .array g, .array h => Group.beq g h
  | .map g, .map h => Group.beq g h
  | .tagIn a b, .tagIn c d => Ty.beq a c && Ty.beq b d
  | .and a b, .and c d => Ty.beq a c && Ty.beq b d
  | .cmp o n, .cmp p m => o == p && n == m
  | .floatW a, .floatW b => a == b
  | .floatLit a, .floatLit b => a == b
  | .rangeF a b i, .rangeF c d j => a == c && b == d && i == j
  | .regexp p r, .regexp q s => p == q && r.regex == s.regex
  | .bitsOf a, .bitsOf b => Ty.beq a b
  | _, _ => false

def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false

def Group.beq : Group → Group → Bool
  | .empty, .empty => true
  | .entry o t, .entry p u => o == p && Ty.beq t u
  | .kv o k v c, .kv p l w d => o == p && Ty.beq k l && Ty.beq v w && c == d
  | .seq a b, .seq c d => Group.beq a c && Group.beq b d
  | .alt a b, .alt c d => Group.beq a c && Group.beq b d
  | .ref n as, .ref m bs => n == m && Ty.beqList as bs
  | .rep o g, .rep p h => o == p && Group.beq g h
  | _, _ => false
end

theorem Regex.Compiled.eq_of_regex : ∀ {r s : Regex.Compiled}, r.regex = s.regex → r = s
  | ⟨_, _, h1⟩, ⟨_, _, h2⟩, h => by simp only at h; subst h h1 h2; rfl

mutual
theorem Ty.beq_sound : ∀ (a b : Ty), Ty.beq a b = true → a = b
  | .rangeOf a1 a2 _, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [Ty.beq_sound a1 _ h.1.1, Ty.beq_sound a2 _ h.1.2, h.2]
  | .cborOf a1 _, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [Ty.beq_sound a1 _ h.1, h.2]
  | .ref _ as, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [h.1, Ty.beqList_sound as _ h.2]
  | .alt a1 a2, b, h | .tagIn a1 a2, b, h | .and a1 a2, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [Ty.beq_sound a1 _ h.1, Ty.beq_sound a2 _ h.2]
  | .array g, b, h | .map g, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [Group.beq_sound g _ h]
  | .bitsOf a1, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [Ty.beq_sound a1 _ h]
  | .regexp _ _, b, h => by
    cases b <;> simp [Ty.beq] at h
    rw [h.1, Regex.Compiled.eq_of_regex h.2]
  | .eqVal _, b, h | .neVal _, b, h => by cases b <;> simp [Ty.beq] at h
  | .any, b, h | .simpleIn _ _, b, h | .nothing _, b, h | .uint, b, h | .nint, b, h | .tstr, b, h
  | .bstr, b, h | .bool, b, h | .null, b, h | .undefined, b, h | .intLit _, b, h | .textLit _, b, h
  | .bytesLit _, b, h | .boolLit _, b, h | .sizeIn _ _, b, h | .param _, b, h | .cmp _ _, b, h
  | .floatW _, b, h | .floatLit _, b, h | .rangeF _ _ _, b, h => by
    cases b <;> simp_all [Ty.beq]

theorem Ty.beqList_sound : ∀ (as bs : List Ty), Ty.beqList as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [Ty.beqList]
  | a :: as, bs, h => by
    cases bs <;> simp [Ty.beqList] at h
    rw [Ty.beq_sound a _ h.1, Ty.beqList_sound as _ h.2]

theorem Group.beq_sound : ∀ (g h : Group), Group.beq g h = true → g = h
  | .empty, h, e => by cases h <;> simp_all [Group.beq]
  | .entry _ t, h, e => by
    cases h <;> simp [Group.beq] at e
    rw [e.1, Ty.beq_sound t _ e.2]
  | .kv _ k v _, h, e => by
    cases h <;> simp [Group.beq] at e
    rw [e.1.1.1, Ty.beq_sound k _ e.1.1.2, Ty.beq_sound v _ e.1.2, e.2]
  | .seq a b, h, e | .alt a b, h, e => by
    cases h <;> simp [Group.beq] at e
    rw [Group.beq_sound a _ e.1, Group.beq_sound b _ e.2]
  | .ref _ as, h, e => by
    cases h <;> simp [Group.beq] at e
    rw [e.1, Ty.beqList_sound as _ e.2]
  | .rep _ g, h, e => by
    cases h <;> simp [Group.beq] at e
    rw [e.1, Group.beq_sound g _ e.2]
end

/-! ## Numbered data items -/

/-- A data item with a number on it and on each item inside, and the item
itself, so that `forget` costs nothing. -/
inductive NCBOR where
  | leaf (id : Nat) (v : CBOR)
  | array (id : Nat) (v : CBOR) (xs : List NCBOR)
  | map (id : Nat) (v : CBOR) (kvs : List (NCBOR × NCBOR))
  | tag (id : Nat) (v : CBOR) (t : Nat) (w : NCBOR)
  deriving Inhabited

namespace NCBOR

def id : NCBOR → Nat
  | .leaf i _ | .array i _ _ | .map i _ _ | .tag i _ _ _ => i

/-- The data item. -/
def forget : NCBOR → CBOR
  | .leaf _ v | .array _ v _ | .map _ v _ | .tag _ v _ _ => v

def forgetP (p : NCBOR × NCBOR) : CBOR × CBOR := (p.1.forget, p.2.forget)

end NCBOR

/-- Items with nothing inside them. -/
def CBOR.isLeaf : CBOR → Bool
  | .array _ | .map _ | .tag _ _ => false
  | _ => true

/-- `n` is numbered consistently with `E`, which gives the item with each
number: every item in `n` is the item `E` gives for its number, and its parts
are the parts of that item. -/
inductive NCBOR.Good (E : Nat → Option CBOR) : NCBOR → Prop
  | leaf : E i = some v → v.isLeaf = true → Good E (.leaf i v)
  | array : E i = some v → v = .array (xs.map forget) → (∀ x ∈ xs, Good E x) →
      Good E (.array i v xs)
  | map : E i = some v → v = .map (kvs.map forgetP) → (∀ p ∈ kvs, Good E p.1) →
      (∀ p ∈ kvs, Good E p.2) →
      Good E (.map i v kvs)
  | tag : E i = some v → v = .tag t w.forget → Good E w → Good E (.tag i v t w)

/-- `E'` gives every item `E` gives. -/
def Grows (E E' : Nat → Option CBOR) : Prop := ∀ i v, E i = some v → E' i = some v

theorem Grows.trans {E E' E'' : Nat → Option CBOR} (h : Grows E E') (h' : Grows E' E'') :
    Grows E E'' := fun i v hi => h' i v (h i v hi)

theorem NCBOR.Good.grow {E E' : Nat → Option CBOR} (hE : Grows E E') :
    ∀ {n}, Good E n → Good E' n := by
  intro n h
  induction h with
  | leaf hi hl => exact .leaf (hE _ _ hi) hl
  | array hi hv _ ih => exact .array (hE _ _ hi) hv ih
  | map hi hv _ _ ih1 ih2 => exact .map (hE _ _ hi) hv ih1 ih2
  | tag hi hv _ ih => exact .tag (hE _ _ hi) hv ih

theorem NCBOR.Good.get {E : Nat → Option CBOR} : ∀ {n}, Good E n → E n.id = some n.forget
  | _, .leaf hi _ | _, .array hi _ _ | _, .map hi _ _ _ | _, .tag hi _ _ => hi

/-! ## Numbering

Each item gets the next number, before the items inside it (in order). Lists
are walked with an accumulator, so that long arrays and maps take no stack. -/

mutual
def number : CBOR → Nat → NCBOR × Nat
  | v@(.array xs), c =>
    let (ys, c') := numberL xs (c + 1) []
    (.array c v ys, c')
  | v@(.map kvs), c =>
    let (ps, c') := numberP kvs (c + 1) []
    (.map c v ps, c')
  | v@(.tag t w), c =>
    let (w', c') := number w (c + 1)
    (.tag c v t w', c')
  | v, c => (.leaf c v, c + 1)

def numberL : List CBOR → Nat → List NCBOR → List NCBOR × Nat
  | [], c, acc => (acc.reverse, c)
  | x :: xs, c, acc =>
    let (y, c') := number x c
    numberL xs c' (y :: acc)

def numberP : List (CBOR × CBOR) → Nat → List (NCBOR × NCBOR) → List (NCBOR × NCBOR) × Nat
  | [], c, acc => (acc.reverse, c)
  | (a, b) :: kvs, c, acc =>
    let (a', c1) := number a c
    let (b', c2) := number b c1
    numberP kvs c2 ((a', b') :: acc)
end

/-- `E` gives no item numbered `c` or more. -/
def FreeFrom (E : Nat → Option CBOR) (c : Nat) : Prop := ∀ i, c ≤ i → E i = none

/-- `E`, with `v` as item `c`. -/
def extendAt (E : Nat → Option CBOR) (c : Nat) (v : CBOR) : Nat → Option CBOR :=
  fun i => if i = c then some v else E i

theorem extendAt_grows {E : Nat → Option CBOR} {c : Nat} {v : CBOR} (h : FreeFrom E c) :
    Grows E (extendAt E c v) := by
  intro i w hi
  have : i ≠ c := fun e => by subst e; simp [h i (Nat.le_refl _)] at hi
  simp [extendAt, this, hi]

theorem extendAt_free {E : Nat → Option CBOR} {c : Nat} {v : CBOR} (h : FreeFrom E c) :
    FreeFrom (extendAt E c v) (c + 1) := by
  intro i hi
  have : i ≠ c := by omega
  simp [extendAt, this, h i (by omega)]

theorem number_leaf : ∀ (v : CBOR), v.isLeaf = true → ∀ c, number v c = (.leaf c v, c + 1)
  | .array _, h, _ | .map _, h, _ | .tag _ _, h, _ => by simp [CBOR.isLeaf] at h
  | .uint _, _, _ | .nint _, _, _ | .bytes _, _, _ | .text _, _, _ | .float _ _, _, _
  | .bool _, _, _ | .null, _, _ | .undefined, _, _ | .simple _, _, _ => by simp [number]

theorem number_good_leaf (v : CBOR) (hv : v.isLeaf = true) (c : Nat) (E : Nat → Option CBOR)
    (hE : FreeFrom E c) :
    ∃ E', Grows E E' ∧ FreeFrom E' (number v c).2 ∧ NCBOR.Good E' (number v c).1 ∧
      (number v c).1.forget = v := by
  rw [number_leaf v hv c]
  exact ⟨_, extendAt_grows (v := v) hE, extendAt_free hE, .leaf (by simp [extendAt]) hv, rfl⟩

mutual
theorem number_good :∀ (v : CBOR) (c : Nat) (E : Nat → Option CBOR), FreeFrom E c →
    ∃ E', Grows E E' ∧ FreeFrom E' (number v c).2 ∧ NCBOR.Good E' (number v c).1 ∧
      (number v c).1.forget = v
  | .array xs, c, E, hE => by
    have h1 := extendAt_grows (v := .array xs) hE
    obtain ⟨E', hg, hf, hgood, hfor⟩ := numberL_good xs (c + 1) [] _ (extendAt_free hE) (by simp)
    refine ⟨E', h1.trans hg, ?_, ?_, ?_⟩
    · simpa [number] using hf
    · simp only [number]
      exact .array (hg _ _ (by simp [extendAt])) (by simpa using hfor.symm) hgood
    · simp [number, NCBOR.forget]
  | .map kvs, c, E, hE => by
    have h1 := extendAt_grows (v := .map kvs) hE
    obtain ⟨E', hg, hf, hgood, hfor⟩ := numberP_good kvs (c + 1) [] _ (extendAt_free hE) (by simp)
    refine ⟨E', h1.trans hg, ?_, ?_, ?_⟩
    · simpa [number] using hf
    · simp only [number]
      exact .map (hg _ _ (by simp [extendAt])) (by simpa using hfor.symm) (fun p hp => (hgood p hp).1)
        (fun p hp => (hgood p hp).2)
    · simp [number, NCBOR.forget]
  | .tag t w, c, E, hE => by
    have h1 := extendAt_grows (v := .tag t w) hE
    obtain ⟨E', hg, hf, hgood, hfor⟩ := number_good w (c + 1) _ (extendAt_free hE)
    refine ⟨E', h1.trans hg, ?_, ?_, ?_⟩
    · simpa [number] using hf
    · simp only [number]
      exact .tag (hg _ _ (by simp [extendAt])) (by rw [hfor]) hgood
    · simp [number, NCBOR.forget]
  | .uint n, c, E, hE => number_good_leaf (.uint n) rfl c E hE
  | .nint n, c, E, hE => number_good_leaf (.nint n) rfl c E hE
  | .bytes b, c, E, hE => number_good_leaf (.bytes b) rfl c E hE
  | .text s, c, E, hE => number_good_leaf (.text s) rfl c E hE
  | .float w b, c, E, hE => number_good_leaf (.float w b) rfl c E hE
  | .bool b, c, E, hE => number_good_leaf (.bool b) rfl c E hE
  | .null, c, E, hE => number_good_leaf .null rfl c E hE
  | .undefined, c, E, hE => number_good_leaf .undefined rfl c E hE
  | .simple n, c, E, hE => number_good_leaf (.simple n) rfl c E hE

theorem numberL_good : ∀ (xs : List CBOR) (c : Nat) (acc : List NCBOR) (E : Nat → Option CBOR),
    FreeFrom E c → (∀ y ∈ acc, NCBOR.Good E y) →
    ∃ E', Grows E E' ∧ FreeFrom E' (numberL xs c acc).2 ∧
      (∀ y ∈ (numberL xs c acc).1, NCBOR.Good E' y) ∧
      (numberL xs c acc).1.map NCBOR.forget = acc.reverse.map NCBOR.forget ++ xs
  | [], c, acc, E, hE, hacc => ⟨E, fun _ _ h => h, by simpa [numberL] using hE,
      by simpa [numberL] using hacc, by simp [numberL]⟩
  | x :: xs, c, acc, E, hE, hacc => by
    obtain ⟨E1, hg1, hf1, hgood1, hfor1⟩ := number_good x c E hE
    obtain ⟨E2, hg2, hf2, hgood2, hfor2⟩ := numberL_good xs (number x c).2
      ((number x c).1 :: acc) E1 hf1 (by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hgood1
        · exact (hacc y hy).grow hg1)
    refine ⟨E2, hg1.trans hg2, ?_, ?_, ?_⟩
    · simpa [numberL] using hf2
    · simpa [numberL] using hgood2
    · simp only [numberL, hfor2, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        hfor1, List.append_assoc, List.singleton_append]

theorem numberP_good : ∀ (kvs : List (CBOR × CBOR)) (c : Nat) (acc : List (NCBOR × NCBOR))
    (E : Nat → Option CBOR), FreeFrom E c → (∀ p ∈ acc, NCBOR.Good E p.1 ∧ NCBOR.Good E p.2) →
    ∃ E', Grows E E' ∧ FreeFrom E' (numberP kvs c acc).2 ∧
      (∀ p ∈ (numberP kvs c acc).1, NCBOR.Good E' p.1 ∧ NCBOR.Good E' p.2) ∧
      (numberP kvs c acc).1.map NCBOR.forgetP = acc.reverse.map NCBOR.forgetP ++ kvs
  | [], c, acc, E, hE, hacc => ⟨E, fun _ _ h => h, by simpa [numberP] using hE,
      by simpa [numberP] using hacc, by simp [numberP]⟩
  | (a, b) :: kvs, c, acc, E, hE, hacc => by
    obtain ⟨E1, hg1, hf1, hgood1, hfor1⟩ := number_good a c E hE
    obtain ⟨E2, hg2, hf2, hgood2, hfor2⟩ := number_good b (number a c).2 E1 hf1
    obtain ⟨E3, hg3, hf3, hgood3, hfor3⟩ := numberP_good kvs (number b (number a c).2).2
      (((number a c).1, (number b (number a c).2).1) :: acc) E2 hf2 (by
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hgood1.grow hg2, hgood2⟩
        · exact ⟨((hacc p hp).1.grow hg1).grow hg2, ((hacc p hp).2.grow hg1).grow hg2⟩)
    refine ⟨E3, (hg1.trans hg2).trans hg3, ?_, ?_, ?_⟩
    · simpa [numberP] using hf3
    · simpa [numberP] using hgood3
    · simp only [numberP, hfor3, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        NCBOR.forgetP, hfor1, hfor2, List.append_assoc, List.singleton_append]
end

/-- Numbering an item from 0 gives a consistent numbering of it. -/
theorem number_good₀ (v : CBOR) :
    ∃ E, NCBOR.Good E (number v 0).1 ∧ (number v 0).1.forget = v := by
  obtain ⟨E, -, -, h, hf⟩ := number_good v 0 (fun _ => none) (fun _ _ => rfl)
  exact ⟨E, h, hf⟩

/-! ## The remembering checker

The checker passes along a `Memo`: the table, and the least fuel left so far
(`slack`). The table holds, for an item's number, the types checked against
it, with the outcome and the fuel it needs. -/

structure Memo where
  table : Std.HashMap Nat (List (Ty × Nat × Bool))
  /-- What has been computed so far gives the same outcomes with this much less
  fuel. -/
  slack : Nat

def Memo.lower (st : Memo) (s : Nat) : Memo := { st with slack := min st.slack s }

/-- What the table says about `t`, from the list for an item. -/
def findMemo (t : Ty) : List (Ty × Nat × Bool) → Option (Nat × Bool)
  | [] => none
  | (u, need, b) :: l => if Ty.beq t u then some (need, b) else findMemo t l

/-- `checkTyN` at fuel `F`, tried first with less fuel (`k`, then twice as much,
and so on), and the fuel the outcome needs. -/
def tryFuel (look : String → Option Rule) (t : Ty) (v : CBOR) (F : Nat) (k : Nat) :
    Option Bool × Nat :=
  if k < F then
    match checkTyN look k t v with
    | some b => (some b, k)
    | none => tryFuel look t v F (2 * k + 1)
  else (checkTyN look F t v, F)
termination_by F - k

/-- A check without the table, for types that don't lead to a cycle. -/
def pureAt (look : String → Option Rule) (F : Nat) (t : Ty) (v : CBOR) (st : Memo) :
    Option Bool × Memo :=
  let (r, need) := tryFuel look t v F 64
  (r, st.lower (F - need))

/-- Compute the outcome for `t` and `n`, and remember it with the fuel it
needs: `fuel` less the slack of the computation alone. -/
def rememberRun (fuel : Nat) (t : Ty) (n : NCBOR) (compute : Memo → Option Bool × Memo)
    (st : Memo) : Option Bool × Memo :=
  match compute { st with slack := fuel } with
  | (some b, st') =>
    (some b, { table := st'.table.insert n.id ((t, fuel - st'.slack, b) :: st'.table[n.id]?.getD []),
               slack := min st.slack st'.slack })
  | (none, st') => (none, { st' with slack := min st.slack st'.slack })

/-- The outcome for `t` and `n` from the table, if it is there and needs no
more than `fuel`; otherwise computed and remembered. -/
def remember (fuel : Nat) (t : Ty) (n : NCBOR) (compute : Memo → Option Bool × Memo)
    (st : Memo) : Option Bool × Memo :=
  match st.table[n.id]?.bind (findMemo t) with
  | some (need, b) =>
    if need ≤ fuel then (some b, st.lower (fuel - need)) else rememberRun fuel t n compute st
  | none => rememberRun fuel t n compute st

/-- Whether checks against `n` are worth remembering: all but those against
items with no parts and no embedded CBOR, whose checks don't recurse into the
data. Leaving those out keeps the table small for long arrays and maps. -/
def NCBOR.worthKeeping : NCBOR → Bool
  | .leaf _ (.bytes _) => true
  | .leaf _ _ => false
  | _ => true

/-- A check of `t` where it meets an item: remembered if `t` is recursive. -/
def checkAt (look : String → Option Rule) (isRec : Ty → Bool) (fuel : Nat) (t : Ty)
    (compute : NCBOR → Memo → Option Bool × Memo) : NCBOR → Memo → Option Bool × Memo :=
  if isRec t then fun n => if n.worthKeeping then remember fuel t n (compute n) else compute n
  else fun n => pureAt look fuel t n.forget

/-- `arrRepsGo`, passing the table along. -/
def arrRepsM (f : NCBOR → Memo → Option Bool × Memo) :
    Nat → Option Nat → List NCBOR → Memo → Option (Nat × List NCBOR) × Memo
  | k, _, [], st => (some (k, []), st)
  | k, allow, x :: xs, st =>
    if allow = some 0 then (some (k, x :: xs), st) else
    match f x st with
    | (none, st) => (none, st)
    | (some true, st) => arrRepsM f (k + 1) (Occ.dec allow) xs st
    | (some false, st) => (some (k, x :: xs), st)

/-- `mapRepsGo`, passing the table along. -/
def mapRepsM (fk fv : NCBOR → Memo → Option Bool × Memo) (cut : Bool) :
    Nat → Option Nat → Nat → List (NCBOR × NCBOR) → List (NCBOR × NCBOR) → Memo →
      Option (Option (Nat × List (NCBOR × NCBOR))) × Memo
  | 0, _, _, _, _, st => (none, st)
  | budget + 1, allow, n, skipped, rest, st =>
    if allow = some 0 then (some (some (n, skipped.reverse ++ rest)), st) else
    match rest with
    | [] => (some (some (n, skipped.reverse)), st)
    | (a, b) :: rest' =>
      match fk a st with
      | (none, st) => (none, st)
      | (some false, st) => mapRepsM fk fv cut (budget + 1) allow n ((a, b) :: skipped) rest' st
      | (some true, st) =>
        match fv b st with
        | (none, st) => (none, st)
        | (some true, st) => mapRepsM fk fv cut budget (Occ.dec allow) (n + 1) skipped rest' st
        | (some false, st) =>
          if cut then (some none, st)
          else mapRepsM fk fv cut (budget + 1) allow n ((a, b) :: skipped) rest' st

/-- `arrGRepsN`, passing the table along. -/
def arrGRepsM (f : List NCBOR → Nat → Memo → Option (Option (List NCBOR × Nat)) × Memo) :
    Nat → Nat → Option Nat → List NCBOR → Nat → Memo → Option (Option (List NCBOR × Nat)) × Memo
  | 0, _, _, _, _, st => (none, st)
  | budget + 1, lo, allow, xs, n, st =>
    if allow = some 0 then (some (if lo = 0 then some (xs, n) else none), st) else
    match f xs n st with
    | (none, st) => (none, st)
    | (some none, st) => (some (if lo = 0 then some (xs, n) else none), st)
    | (some (some (ys, m)), st) =>
      if m < n then arrGRepsM f budget (lo - 1) (Occ.dec allow) ys m st
      else (some (some (xs, n)), st)

/-- `MapOut`, on numbered members. -/
inductive MapOutM where
  | ok (rest : List (NCBOR × NCBOR))
  | fail
  | cut

def MapOutM.forget : MapOutM → MapOut
  | .ok rest => .ok (rest.map NCBOR.forgetP)
  | .fail => .fail
  | .cut => .cut

def MapOutM.done : MapOutM → Bool
  | .ok [] => true
  | _ => false

/-- `repsOutN`, on numbered members. -/
def repsOutM (o : Occ) (n : Nat) : Option (Nat × List (NCBOR × NCBOR)) → MapOutM × Nat
  | none => (.cut, 0)
  | some (k, rest) => if o.lo ≤ k then (.ok rest, n - k) else (.fail, 0)

/-- `mapGRepsN`, passing the table along. -/
def mapGRepsM (f : List (NCBOR × NCBOR) → Nat → Memo → Option (MapOutM × Nat) × Memo) :
    Nat → Nat → Option Nat → List (NCBOR × NCBOR) → Nat → Memo → Option (MapOutM × Nat) × Memo
  | 0, _, _, _, _, st => (none, st)
  | budget + 1, lo, allow, kvs, n, st =>
    if allow = some 0 then (some (if lo = 0 then (.ok kvs, n) else (.fail, 0)), st) else
    match f kvs n st with
    | (none, st) => (none, st)
    | (some (.fail, _), st) => (some (if lo = 0 then (.ok kvs, n) else (.fail, 0)), st)
    | (some (.cut, _), st) => (some (.cut, 0), st)
    | (some (.ok kvs', m), st) =>
      if m < n then mapGRepsM f budget (lo - 1) (Occ.dec allow) kvs' m st
      else (some (.ok kvs, n), st)

mutual
/-- `checkTyN` on a numbered item, passing the table along. Each step lowers
the slack to the fuel left: the outcome needs at least one more than that. -/
def checkTyM (look : String → Option Rule) (isRec : Ty → Bool) :
    Nat → Ty → NCBOR → Memo → Option Bool × Memo
  | 0, _, _, st => (none, st)
  | fuel + 1, t, n, st0 =>
    let st := st0.lower fuel
    match t with
    | .cborOf inner seq =>
      match n.forget with
      | .bytes b =>
        match CBOR.decodeContent seq b with
        | some w =>
          if w.distinct then
            if isRec inner then
              -- The embedded items are numbered on their own, with a table of their own.
              let (r, st') := checkTyM look isRec fuel inner (number w 0).1 { table := {}, slack := fuel }
              (r, st.lower st'.slack)
            else pureAt look fuel inner w st
          else (some false, st)
        | none => (some false, st)
      | _ => (some false, st)
    | .ref name args =>
      match typeIn look name args with
      | some t => checkTyM look isRec fuel t n st
      | none => (some false, st)
    | .param _ => (some false, st)
    | .alt a b =>
      match checkTyM look isRec fuel a n st with
      | (some true, st) => (some true, st)
      | (some false, st) => checkTyM look isRec fuel b n st
      | (none, st) => (none, st)
    | .array g =>
      match n with
      | .array _ _ xs =>
        match arrGM look isRec fuel g xs xs.length st with
        | (some (some ([], _)), st) => (some true, st)
        | (some _, st) => (some false, st)
        | (none, st) => (none, st)
      | _ => (some false, st)
    | .map g =>
      match n with
      | .map _ _ kvs =>
        match mapGM look isRec fuel g kvs kvs.length st with
        | (some r, st) => (some r.1.done, st)
        | (none, st) => (none, st)
      | _ => (some false, st)
    | .tagIn num t =>
      match n with
      | .tag _ _ m w =>
        if primMatch num (.uint m) then checkAt look isRec fuel t (checkTyM look isRec fuel t) w st
        else (some false, st)
      | _ => (some false, st)
    | .and a b =>
      match checkTyM look isRec fuel a n st with
      | (some true, st) => checkTyM look isRec fuel b n st
      | (some false, st) => (some false, st)
      | (none, st) => (none, st)
    | .bitsOf ctl => pureAt look (fuel + 1) (.bitsOf ctl) n.forget st
    | t => (some (primMatch t n.forget), st)

/-- `arrGN` on numbered items, passing the table along. -/
def arrGM (look : String → Option Rule) (isRec : Ty → Bool) :
    Nat → Group → List NCBOR → Nat → Memo → Option (Option (List NCBOR × Nat)) × Memo
  | 0, _, _, _, st => (none, st)
  | fuel + 1, g, xs, n, st0 =>
    let st := st0.lower fuel
    match g with
    | .empty => (some (some (xs, n)), st)
    | .entry o t | .kv o _ t _ =>
      match arrRepsM (checkAt look isRec fuel t (checkTyM look isRec fuel t)) 0 o.hi xs st with
      | (none, st) => (none, st)
      | (some (k, rest), st) => (some (if o.lo ≤ k then some (rest, n - k) else none), st)
    | .seq a b =>
      match arrGM look isRec fuel a xs n st with
      | (some (some (ys, m)), st) => arrGM look isRec fuel b ys m st
      | (some none, st) => (some none, st)
      | (none, st) => (none, st)
    | .alt a b =>
      match arrGM look isRec fuel a xs n st with
      | (some (some r), st) => (some (some r), st)
      | (some none, st) => arrGM look isRec fuel b xs n st
      | (none, st) => (none, st)
    | .ref name args =>
      match groupIn look name args with
      | some g => arrGM look isRec fuel g xs n st
      | none => (some none, st)
    | .rep o g => arrGRepsM (arrGM look isRec fuel g) (n + 1) o.lo o.hi xs n st

/-- `mapGN` on numbered members, passing the table along. -/
def mapGM (look : String → Option Rule) (isRec : Ty → Bool) :
    Nat → Group → List (NCBOR × NCBOR) → Nat → Memo → Option (MapOutM × Nat) × Memo
  | 0, _, _, _, st => (none, st)
  | fuel + 1, g, kvs, n, st0 =>
    let st := st0.lower fuel
    match g with
    | .empty => (some (.ok kvs, n), st)
    | .entry _ _ => (some (.fail, 0), st)
    | .kv o k v cut =>
      match mapRepsM (checkAt look isRec fuel k (checkTyM look isRec fuel k))
          (checkAt look isRec fuel v (checkTyM look isRec fuel v)) cut (n + 1) o.hi 0 [] kvs st with
      | (none, st) => (none, st)
      | (some r, st) => (some (repsOutM o n r), st)
    | .seq a b =>
      match mapGM look isRec fuel a kvs n st with
      | (some (.ok kvs', m), st) => mapGM look isRec fuel b kvs' m st
      | (some r, st) => (some r, st)
      | (none, st) => (none, st)
    | .alt a b =>
      match mapGM look isRec fuel a kvs n st with
      | (some (.fail, _), st) => mapGM look isRec fuel b kvs n st
      | (some r, st) => (some r, st)
      | (none, st) => (none, st)
    | .ref name args =>
      match groupIn look name args with
      | some g => mapGM look isRec fuel g kvs n st
      | none => (some (.fail, 0), st)
    | .rep o g => mapGRepsM (mapGM look isRec fuel g) (n + 1) o.lo o.hi kvs n st
end

/-- `checkTy`, remembering checks of recursive types against items. If `t`
leads to no cycle of references, the check is `checkTyN`'s. -/
def checkTyMemo (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) : Option Bool :=
  let index := S.index
  let look := fun n => index[n]?
  let R := S.recursive
  let isRec := Ty.reaches R
  if R.isEmpty || !isRec t then checkTyN look fuel t v
  else (checkTyM look isRec fuel t (number v 0).1 { table := {}, slack := fuel }).1


/-! ## The remembering checker computes `checkTy` -/

/-- Every entry of the table is the reference's outcome for its key, where `E`
gives the item with each number. -/
def Memo.Inv (S : Schema) (E : Nat → Option CBOR) (st : Memo) : Prop :=
  ∀ i l, st.table[i]? = some l → ∀ e ∈ l, ∃ v, E i = some v ∧ checkTy S e.2.1 e.1 v = some e.2.2

/-- Run from a state that keeps the invariant `I`, `m` keeps it, lowers the
slack, gives (through `conv`) the reference outcome `ref F`, and an outcome that
holds within `F` less the slack; `Q` holds of its outcome. -/
def Spec (I : Memo → Prop) (m : Memo → Option α × Memo) (ref : Nat → Option β) (conv : α → β)
    (Q : α → Prop) (F : Nat) : Prop :=
  ∀ st r st', I st → m st = (r, st') →
    I st' ∧ st'.slack ≤ st.slack ∧ r.map conv = ref F ∧
      ∀ a, r = some a → Q a ∧ ref (F - st'.slack) = some (conv a)

theorem Memo.Inv.lower {S E} {st : Memo} (h : Memo.Inv S E st) (s : Nat) : Memo.Inv S E (st.lower s) := h

theorem Memo.Inv.slack {S E} {st : Memo} (h : Memo.Inv S E st) (s : Nat) :
    Memo.Inv S E { st with slack := s } := h

theorem tryFuel_spec (S : Schema) (t : Ty) (v : CBOR) (F : Nat) : ∀ k,
    (tryFuel S.lookup t v F k).1 = checkTy S F t v ∧ (tryFuel S.lookup t v F k).2 ≤ F ∧
      ∀ b, (tryFuel S.lookup t v F k).1 = some b → checkTy S (tryFuel S.lookup t v F k).2 t v = some b := by
  intro k
  fun_induction tryFuel S.lookup t v F k with
  | case1 k hk b hb =>
    rw [(checkTyN_eq S k).1] at hb
    refine ⟨(checkTy_le hb (by omega)).symm, by omega, ?_⟩
    intro b' h; cases h; exact hb
  | case2 k hk hb ih => exact ih
  | case3 k hk =>
    refine ⟨by simp [(checkTyN_eq S F).1], Nat.le_refl _, fun b h => by simpa [(checkTyN_eq S F).1] using h⟩

theorem pureAt_spec (S : Schema) (E) (F : Nat) (t : Ty) (v : CBOR) :
    Spec (Memo.Inv S E) (pureAt S.lookup F t v) (fun j => checkTy S j t v) id (fun _ => True) F := by
  intro st r st' hI h
  obtain ⟨h1, h2, h3⟩ := tryFuel_spec S t v F 64
  simp only [pureAt] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine ⟨hI.lower _, Nat.min_le_left _ _, by simp [h1], fun a ha => ⟨trivial, ?_⟩⟩
  refine checkTy_le (h3 a ha) ?_
  simp only [Memo.lower]; omega

theorem findMemo_mem {t : Ty} : ∀ {l : List (Ty × Nat × Bool)} {need b},
    findMemo t l = some (need, b) → (t, need, b) ∈ l
  | [], _, _, h => by simp [findMemo] at h
  | (u, n', b') :: l, need, b, h => by
    simp only [findMemo] at h
    split at h
    · rename_i hb
      cases h; rw [Ty.beq_sound _ _ hb]; simp
    · exact List.mem_cons_of_mem _ (findMemo_mem h)

theorem rememberRun_spec (S : Schema) (E) (fuel : Nat) (t : Ty) (n : NCBOR) (hn : NCBOR.Good E n)
    (compute : Memo → Option Bool × Memo)
    (hc : Spec (Memo.Inv S E) compute (fun j => checkTy S j t n.forget) id (fun _ => True) fuel) :
    Spec (Memo.Inv S E) (rememberRun fuel t n compute) (fun j => checkTy S j t n.forget) id
      (fun _ => True) fuel := by
  intro st r st' hI h
  rcases hcomp : compute { st with slack := fuel } with ⟨r1, st1⟩
  obtain ⟨hI1, hs1, he1, hv1⟩ := hc _ r1 st1 (hI.slack fuel) hcomp
  simp only at hs1
  simp only [rememberRun, hcomp] at h
  cases r1 with
  | none =>
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI1, Nat.min_le_left _ _, he1, by simp⟩
  | some b =>
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have hb := (hv1 b rfl).2
    refine ⟨?_, Nat.min_le_left _ _, he1, fun a ha => ⟨trivial, ?_⟩⟩
    · intro i l hl e he
      simp only [Std.HashMap.getElem?_insert] at hl
      split at hl
      · rename_i hi
        have hi : n.id = i := by simpa using hi
        subst hi
        cases hl
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, hn.get, hb⟩
        · cases hl' : st1.table[n.id]? with
          | none => simp [hl'] at he
          | some l' => simp [hl'] at he; exact hI1 _ _ hl' e he
      · exact hI1 i l hl e he
    · cases ha
      exact checkTy_le hb (by simp only; omega)

theorem remember_spec (S : Schema) (E) (fuel : Nat) (t : Ty) (n : NCBOR) (hn : NCBOR.Good E n)
    (compute : Memo → Option Bool × Memo)
    (hc : Spec (Memo.Inv S E) compute (fun j => checkTy S j t n.forget) id (fun _ => True) fuel) :
    Spec (Memo.Inv S E) (remember fuel t n compute) (fun j => checkTy S j t n.forget) id
      (fun _ => True) fuel := by
  intro st r st' hI h
  simp only [remember] at h
  split at h
  · rename_i need b hf
    split at h
    · rename_i hle
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      -- The entry is the reference's outcome at `need`, so at any more fuel.
      obtain ⟨l, hl, hfl⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨v, hv, hc'⟩ := hI _ _ hl _ (findMemo_mem hfl)
      rw [hn.get] at hv; cases hv
      refine ⟨hI.lower _, Nat.min_le_left _ _, by simp [checkTy_le hc' hle], fun a ha => ⟨trivial, ?_⟩⟩
      cases ha
      exact checkTy_le hc' (by simp only [Memo.lower]; omega)
    · exact rememberRun_spec S E fuel t n hn compute hc st r st' hI h
  · exact rememberRun_spec S E fuel t n hn compute hc st r st' hI h

theorem checkAt_spec (S : Schema) (E) (isRec : Ty → Bool) (fuel : Nat) (t : Ty)
    (compute : NCBOR → Memo → Option Bool × Memo)
    (hc : ∀ n, NCBOR.Good E n →
      Spec (Memo.Inv S E) (compute n) (fun j => checkTy S j t n.forget) id (fun _ => True) fuel)
    (n : NCBOR) (hn : NCBOR.Good E n) :
    Spec (Memo.Inv S E) (checkAt S.lookup isRec fuel t compute n) (fun j => checkTy S j t n.forget) id
      (fun _ => True) fuel := by
  unfold checkAt
  split
  · simp only []
    split
    · exact remember_spec S E fuel t n hn _ (hc n hn)
    · exact hc n hn
  · exact pureAt_spec S E fuel t n.forget

theorem arrRepsM_spec (S : Schema) (E) {f : NCBOR → Memo → Option Bool × Memo} {t : Ty} {F : Nat}
    (hf : ∀ x, NCBOR.Good E x →
      Spec (Memo.Inv S E) (f x) (fun j => checkTy S j t x.forget) id (fun _ => True) F) :
    ∀ (xs : List NCBOR) (k : Nat) (allow : Option Nat), (∀ x ∈ xs, NCBOR.Good E x) →
    Spec (Memo.Inv S E) (arrRepsM f k allow xs)
      (fun j => arrRepsGo (checkTy S j t) k allow (xs.map NCBOR.forget))
      (fun p => (p.1, p.2.map NCBOR.forget)) (fun p => ∀ x ∈ p.2, NCBOR.Good E x) F := by
  intro xs
  induction xs with
  | nil =>
    intro k allow _ st r st' hI h
    simp only [arrRepsM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, Nat.le_refl _, by simp [arrRepsGo], fun a ha => by cases ha; simp [arrRepsGo]⟩
  | cons x xs ih =>
    intro k allow hxs st r st' hI h
    have hx := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, NCBOR.Good E y := fun y hy => hxs y (by simp [hy])
    by_cases ha : allow = some 0
    · simp only [arrRepsM, ha, ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hI, Nat.le_refl _, by simp [arrRepsGo, ha], fun a ha' => by
        cases ha'; exact ⟨hxs, by simp [arrRepsGo, ha]⟩⟩
    simp only [arrRepsM, ha, ite_false] at h
    rcases hfx : f x st with ⟨rx, st1⟩
    obtain ⟨hI1, hs1, he1, hv1⟩ := hf x hx st rx st1 hI hfx
    rw [hfx] at h
    simp only at he1
    cases rx with
    | none =>
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hI1, hs1, ?_, by simp⟩
      simp [arrRepsGo, ha, ← he1]
    | some b =>
      have hv := (hv1 b rfl).2
      simp only [Option.map_some, id] at he1 hv
      cases b with
      | false =>
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hI1, hs1, by simp [arrRepsGo, ha, ← he1], fun a ha' => ?_⟩
        cases ha'
        exact ⟨hxs, by simp [arrRepsGo, ha, hv]⟩
      | true =>
        obtain ⟨hI2, hs2, he2, hv2⟩ := ih (k + 1) (Occ.dec allow) hxs' st1 r st' hI1 h
        refine ⟨hI2, Nat.le_trans hs2 hs1, by simp [arrRepsGo, ha, ← he1, he2], fun a ha' => ?_⟩
        obtain ⟨hq, hr⟩ := hv2 a ha'
        refine ⟨hq, ?_⟩
        have := checkTy_le hv (show F - st1.slack ≤ F - st'.slack by omega)
        simp [arrRepsGo, ha, this, hr]

/-- The members of a map, numbered consistently with `E`. -/
def GoodP (E : Nat → Option CBOR) (kvs : List (NCBOR × NCBOR)) : Prop :=
  ∀ q ∈ kvs, NCBOR.Good E q.1 ∧ NCBOR.Good E q.2

theorem mapRepsM_spec (S : Schema) (E) {fk fv : NCBOR → Memo → Option Bool × Memo} {tk tv : Ty}
    {cut : Bool} {F : Nat}
    (hk : ∀ x, NCBOR.Good E x →
      Spec (Memo.Inv S E) (fk x) (fun j => checkTy S j tk x.forget) id (fun _ => True) F)
    (hv : ∀ x, NCBOR.Good E x →
      Spec (Memo.Inv S E) (fv x) (fun j => checkTy S j tv x.forget) id (fun _ => True) F) :
    ∀ (rest : List (NCBOR × NCBOR)) (budget : Nat) (allow : Option Nat) (n : Nat)
      (skipped : List (NCBOR × NCBOR)), GoodP E skipped → GoodP E rest →
    Spec (Memo.Inv S E) (mapRepsM fk fv cut budget allow n skipped rest)
      (fun j => mapRepsGo (checkTy S j tk) (checkTy S j tv) cut budget allow n
        (skipped.map NCBOR.forgetP) (rest.map NCBOR.forgetP))
      (Option.map fun p => (p.1, p.2.map NCBOR.forgetP))
      (fun o => ∀ p, o = some p → GoodP E p.2) F := by
  intro rest
  induction rest with
  | nil =>
    intro budget allow n skipped hsk _ st r st' hI h
    cases budget with
    | zero =>
      simp only [mapRepsM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hI, Nat.le_refl _, by simp [mapRepsGo], by simp⟩
    | succ budget =>
      by_cases ha : allow = some 0
      · simp only [mapRepsM, ha, ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hI, Nat.le_refl _, by simp [mapRepsGo, ha, List.map_reverse], fun a ha' => ?_⟩
        cases ha'
        refine ⟨fun p hp => ?_, by simp [mapRepsGo, ha, List.map_reverse]⟩
        cases hp; intro q hq; exact hsk q (by simpa using hq)
      · simp only [mapRepsM, ha, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hI, Nat.le_refl _, by simp [mapRepsGo, ha, List.map_reverse], fun a ha' => ?_⟩
        cases ha'
        refine ⟨fun p hp => ?_, by simp [mapRepsGo, ha, List.map_reverse]⟩
        cases hp; intro q hq; exact hsk q (by simpa using hq)
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    intro budget allow n skipped hsk hrest st r st' hI h
    have hab := hrest (a, b) (by simp)
    have hrest' : GoodP E rest := fun q hq => hrest q (by simp [hq])
    have hsk' : GoodP E ((a, b) :: skipped) := by
      intro q hq; rcases List.mem_cons.1 hq with rfl | hq
      · exact hab
      · exact hsk q hq
    cases budget with
    | zero =>
      simp only [mapRepsM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hI, Nat.le_refl _, by simp [mapRepsGo], by simp⟩
    | succ budget =>
      by_cases ha : allow = some 0
      · simp only [mapRepsM, ha, ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hI, Nat.le_refl _, by simp [mapRepsGo, ha, List.map_reverse], fun a' ha' => ?_⟩
        cases ha'
        refine ⟨fun p hp => ?_, by simp [mapRepsGo, ha, List.map_reverse]⟩
        cases hp; intro q hq
        simp only [List.mem_append, List.mem_reverse] at hq
        rcases hq with hq | hq
        · exact hsk q hq
        · exact hrest q hq
      simp only [mapRepsM, ha, ite_false] at h
      rcases hfa : fk a st with ⟨ra, st1⟩
      obtain ⟨hI1, hs1, he1, hv1⟩ := hk a hab.1 st ra st1 hI hfa
      rw [hfa] at h
      simp only at he1
      have hgo : ∀ j, mapRepsGo (checkTy S j tk) (checkTy S j tv) cut (budget + 1) allow n
          (skipped.map NCBOR.forgetP) (((a, b) :: rest).map NCBOR.forgetP) =
          (checkTy S j tk a.forget).bind fun kb =>
            if kb then (checkTy S j tv b.forget).bind fun vb =>
              if vb then mapRepsGo (checkTy S j tk) (checkTy S j tv) cut budget (Occ.dec allow) (n + 1)
                (skipped.map NCBOR.forgetP) (rest.map NCBOR.forgetP)
              else if cut then some none
              else mapRepsGo (checkTy S j tk) (checkTy S j tv) cut (budget + 1) allow n
                (((a, b) :: skipped).map NCBOR.forgetP) (rest.map NCBOR.forgetP)
            else mapRepsGo (checkTy S j tk) (checkTy S j tv) cut (budget + 1) allow n
              (((a, b) :: skipped).map NCBOR.forgetP) (rest.map NCBOR.forgetP) := by
        intro j
        simp only [List.map_cons, mapRepsGo, ha, ite_false, NCBOR.forgetP, Option.bind_eq_bind]
      cases ra with
      | none =>
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hI1, hs1, by simp only []; rw [hgo, ← he1]; rfl, by simp⟩
      | some kb =>
        have hka := (hv1 kb rfl).2
        simp only [Option.map_some, id] at he1 hka
        cases kb with
        | false =>
          obtain ⟨hI2, hs2, he2, hv2⟩ := ih (budget + 1) allow n _ hsk' hrest' st1 r st' hI1 h
          refine ⟨hI2, Nat.le_trans hs2 hs1, by simp only []; rw [hgo, ← he1, he2]; rfl, fun x hx => ?_⟩
          obtain ⟨hq, hr⟩ := hv2 x hx
          refine ⟨hq, ?_⟩
          simp only []; rw [hgo, checkTy_le hka (show F - st1.slack ≤ F - st'.slack by omega)]
          exact hr
        | true =>
          simp only at h
          rcases hfb : fv b st1 with ⟨rb, st2⟩
          obtain ⟨hI2, hs2, he2, hv2⟩ := hv b hab.2 st1 rb st2 hI1 hfb
          rw [hfb] at h
          simp only at he2
          cases rb with
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI2, Nat.le_trans hs2 hs1, by simp only []; rw [hgo, ← he1]; simp [← he2], by simp⟩
          | some vb =>
            have hvb := (hv2 vb rfl).2
            simp only [Option.map_some, id] at he2 hvb
            cases vb with
            | true =>
              obtain ⟨hI3, hs3, he3, hv3⟩ := ih budget (Occ.dec allow) (n + 1) skipped hsk hrest' st2 r st' hI2 h
              simp only [] at he3
              refine ⟨hI3, by omega, by simp only []; rw [hgo, ← he1]; simp [← he2, he3], fun x hx => ?_⟩
              obtain ⟨hq, hr⟩ := hv3 x hx
              refine ⟨hq, ?_⟩
              simp only []; rw [hgo, checkTy_le hka (show F - st1.slack ≤ F - st'.slack by omega)]
              simp [checkTy_le hvb (show F - st2.slack ≤ F - st'.slack by omega), hr]
            | false =>
              cases cut with
              | true =>
                simp only [ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                refine ⟨hI2, by omega, by simp only []; rw [hgo, ← he1]; simp [← he2], fun x hx => ?_⟩
                cases hx
                refine ⟨by simp, ?_⟩
                simp only []; rw [hgo, checkTy_le hka (show F - st1.slack ≤ F - st2.slack by omega)]
                simp [hvb]
              | false =>
                simp only [Bool.false_eq_true, ite_false] at h
                obtain ⟨hI3, hs3, he3, hv3⟩ := ih (budget + 1) allow n _ hsk' hrest' st2 r st' hI2 h
                simp only [] at he3
                refine ⟨hI3, by omega, by simp only []; rw [hgo, ← he1]; simp [← he2, he3], fun x hx => ?_⟩
                obtain ⟨hq, hr⟩ := hv3 x hx
                refine ⟨hq, ?_⟩
                simp only []; rw [hgo, checkTy_le hka (show F - st1.slack ≤ F - st'.slack by omega)]
                simpa [checkTy_le hvb (show F - st2.slack ≤ F - st'.slack by omega)] using hr

/-- How an outcome of `arrGM` reads as one of `arrGN`. -/
def convA : Option (List NCBOR × Nat) → Option (List CBOR × Nat) :=
  Option.map fun p => (p.1.map NCBOR.forget, p.2)

/-- The items left by an outcome of `arrGM` are numbered consistently. -/
def QA (E : Nat → Option CBOR) (o : Option (List NCBOR × Nat)) : Prop :=
  ∀ p, o = some p → ∀ x ∈ p.1, NCBOR.Good E x

theorem convA_eq {o : Option (List NCBOR × Nat)} {r : Option (List CBOR)}
    (h : convA o = withLen r) :
    (o = none ∧ r = none) ∨ ∃ ys, o = some (ys, ys.length) ∧ r = some (ys.map NCBOR.forget) := by
  cases o with
  | none => cases r <;> simp_all [convA, withLen]
  | some p =>
    cases r with
    | none => simp [convA, withLen] at h
    | some ys' =>
      obtain ⟨ys, m⟩ := p
      simp only [convA, withLen, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      exact Or.inr ⟨ys, by simp, rfl⟩

theorem arrGRepsM_spec (S : Schema) (E) {f : List NCBOR → Nat → Memo → Option (Option (List NCBOR × Nat)) × Memo}
    {g : Group} {F : Nat}
    (hf : ∀ ys, (∀ y ∈ ys, NCBOR.Good E y) →
      Spec (Memo.Inv S E) (f ys ys.length) (fun j => withLen <$> arrG S j g (ys.map NCBOR.forget))
        convA (QA E) F) :
    ∀ (budget lo : Nat) (allow : Option Nat) (xs : List NCBOR), (∀ x ∈ xs, NCBOR.Good E x) →
    Spec (Memo.Inv S E) (arrGRepsM f budget lo allow xs xs.length)
      (fun j => withLen <$> arrGReps (arrG S j g) budget lo allow (xs.map NCBOR.forget)) convA (QA E) F := by
  intro budget
  induction budget with
  | zero =>
    intro lo allow xs _ st r st' hI h
    simp only [arrGRepsM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, Nat.le_refl _, by simp [arrGReps], by simp⟩
  | succ budget ih =>
    intro lo allow xs hxs st r st' hI h
    have hdone : ∀ _j : Nat, (withLen <$> some (if lo = 0 then some (xs.map NCBOR.forget) else none) : Option _) =
        some (convA (if lo = 0 then some (xs, xs.length) else none)) := by
      intro j; split <;> simp [withLen, convA]
    have hq : QA E (if lo = 0 then some (xs, xs.length) else none) := by
      intro p hp; split at hp
      · cases hp; exact hxs
      · cases hp
    by_cases ha : allow = some 0
    · simp only [arrGRepsM, ha, ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hI, Nat.le_refl _, by simp only [arrGReps, ha, ite_true, hdone 0]; rfl, fun a ha' => ?_⟩
      cases ha'
      exact ⟨hq, by simp only [arrGReps, ha, ite_true, hdone 0]⟩
    simp only [arrGRepsM, ha, ite_false] at h
    rcases hfx : f xs xs.length st with ⟨rf, st1⟩
    obtain ⟨hI1, hs1, he1, hv1⟩ := hf xs hxs st rf st1 hI hfx
    rw [hfx] at h
    simp only at he1
    have hunf : ∀ j, arrGReps (arrG S j g) (budget + 1) lo allow (xs.map NCBOR.forget) =
        (arrG S j g (xs.map NCBOR.forget)).bind fun o => match o with
          | none => some (if lo = 0 then some (xs.map NCBOR.forget) else none)
          | some ys => if ys.length < (xs.map NCBOR.forget).length then
              arrGReps (arrG S j g) budget (lo - 1) (Occ.dec allow) ys else some (some (xs.map NCBOR.forget)) := by
      intro j; simp only [arrGReps, ha, ite_false, Option.bind_eq_bind]; rfl
    cases hA : arrG S F g (xs.map NCBOR.forget) with
    | none =>
      rw [hA] at he1
      cases rf with
      | some _ => simp at he1
      | none =>
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hI1, hs1, by simp [hunf, hA], by simp⟩
    | some o =>
      rw [hA] at he1
      cases rf with
      | none => simp at he1
      | some o' =>
        have hv := (hv1 o' rfl)
        simp only [Option.map_some, Functor.map, Option.some.injEq] at he1
        rcases convA_eq he1 with ⟨rfl, rfl⟩ | ⟨ys, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hA' : arrG S (F - st1.slack) g (xs.map NCBOR.forget) = some none := by
            simpa [withLen, convA] using hv.2
          refine ⟨hI1, hs1, by simp [hunf, hA, hdone 0], fun a ha' => ?_⟩
          cases ha'
          exact ⟨hq, by simp [hunf, hA', hdone 0]⟩
        · have hA' : arrG S (F - st1.slack) g (xs.map NCBOR.forget) = some (some (ys.map NCBOR.forget)) := by
            obtain ⟨_, h1, _, rfl, rfl, -⟩ := by simpa [withLen, convA] using hv.2
            exact h1
          have hys := hv.1 _ rfl
          simp only at hys
          by_cases hl : ys.length < xs.length
          · simp only [hl, ite_true] at h
            obtain ⟨hI2, hs2, he2, hv2⟩ := ih (lo - 1) (Occ.dec allow) ys hys st1 r st' hI1 h
            refine ⟨hI2, Nat.le_trans hs2 hs1, by simp only [] at he2 ⊢; rw [he2, hunf, hA]; simp [hl], fun a ha' => ?_⟩
            obtain ⟨hq', hr⟩ := hv2 a ha'
            refine ⟨hq', ?_⟩
            simp only [] at hr ⊢
            rw [hunf, arrG_le hA' (show F - st1.slack ≤ F - st'.slack by omega)]
            simpa [hl] using hr
          · simp only [hl, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨hI1, hs1, by simp [hunf, hA, hl, withLen, convA], fun a ha' => ?_⟩
            cases ha'
            exact ⟨fun p hp => by cases hp; exact hxs, by simp [hunf, hA', hl, withLen, convA]⟩

/-- How an outcome of `mapGM` reads as one of `mapGN`. -/
def convM (p : MapOutM × Nat) : MapOut × Nat := (p.1.forget, p.2)

/-- The members left by an outcome of `mapGM` are numbered consistently. -/
def QM (E : Nat → Option CBOR) (p : MapOutM × Nat) : Prop := ∀ r, p.1 = .ok r → GoodP E r

theorem convM_eq {o : MapOutM × Nat} {r : MapOut} (h : convM o = MapOut.withLen r) :
    (∃ ys, o = (.ok ys, ys.length) ∧ r = .ok (ys.map NCBOR.forgetP)) ∨
      (o = (.fail, 0) ∧ r = .fail) ∨ (o = (.cut, 0) ∧ r = .cut) := by
  obtain ⟨o, m⟩ := o
  cases o with
  | ok ys =>
    cases r with
    | ok r =>
      simp only [convM, MapOut.withLen, MapOutM.forget, Prod.mk.injEq, MapOut.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨ys, by simp, rfl⟩
    | fail | cut => simp [convM, MapOut.withLen, MapOutM.forget] at h
  | fail | cut => cases r <;> simp_all [convM, MapOut.withLen, MapOutM.forget]

theorem mapGRepsM_spec (S : Schema) (E) {f : List (NCBOR × NCBOR) → Nat → Memo → Option (MapOutM × Nat) × Memo}
    {g : Group} {F : Nat}
    (hf : ∀ kvs, GoodP E kvs →
      Spec (Memo.Inv S E) (f kvs kvs.length) (fun j => MapOut.withLen <$> mapG S j g (kvs.map NCBOR.forgetP))
        convM (QM E) F) :
    ∀ (budget lo : Nat) (allow : Option Nat) (kvs : List (NCBOR × NCBOR)), GoodP E kvs →
    Spec (Memo.Inv S E) (mapGRepsM f budget lo allow kvs kvs.length)
      (fun j => MapOut.withLen <$> mapGReps (mapG S j g) budget lo allow (kvs.map NCBOR.forgetP))
      convM (QM E) F := by
  intro budget
  induction budget with
  | zero =>
    intro lo allow kvs _ st r st' hI h
    simp only [mapGRepsM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, Nat.le_refl _, by simp [mapGReps], by simp⟩
  | succ budget ih =>
    intro lo allow kvs hkvs st r st' hI h
    have hdone : ∀ _j : Nat, (MapOut.withLen <$> some (if lo = 0 then MapOut.ok (kvs.map NCBOR.forgetP) else .fail) : Option _) =
        some (convM (if lo = 0 then (.ok kvs, kvs.length) else (.fail, 0))) := by
      intro j; split <;> simp [MapOut.withLen, convM, MapOutM.forget]
    have hq : QM E (if lo = 0 then (.ok kvs, kvs.length) else (.fail, 0)) := by
      intro p hp; split at hp
      · cases hp; exact hkvs
      · cases hp
    by_cases ha : allow = some 0
    · simp only [mapGRepsM, ha, ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hI, Nat.le_refl _, by simp only [mapGReps, ha, ite_true, hdone 0]; rfl, fun a ha' => ?_⟩
      cases ha'
      exact ⟨hq, by simp only [mapGReps, ha, ite_true, hdone 0]⟩
    simp only [mapGRepsM, ha, ite_false] at h
    rcases hfx : f kvs kvs.length st with ⟨rf, st1⟩
    obtain ⟨hI1, hs1, he1, hv1⟩ := hf kvs hkvs st rf st1 hI hfx
    rw [hfx] at h
    simp only at he1
    have hunf : ∀ j, mapGReps (mapG S j g) (budget + 1) lo allow (kvs.map NCBOR.forgetP) =
        (mapG S j g (kvs.map NCBOR.forgetP)).bind fun o => match o with
          | .fail => some (if lo = 0 then .ok (kvs.map NCBOR.forgetP) else .fail)
          | .cut => some .cut
          | .ok kvs' => if kvs'.length < (kvs.map NCBOR.forgetP).length then
              mapGReps (mapG S j g) budget (lo - 1) (Occ.dec allow) kvs' else some (.ok (kvs.map NCBOR.forgetP)) := by
      intro j; simp only [mapGReps, ha, ite_false, Option.bind_eq_bind]; rfl
    cases hA : mapG S F g (kvs.map NCBOR.forgetP) with
    | none =>
      rw [hA] at he1
      cases rf with
      | some _ => simp at he1
      | none =>
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hI1, hs1, by simp [hunf, hA], by simp⟩
    | some o =>
      rw [hA] at he1
      cases rf with
      | none => simp at he1
      | some o' =>
        have hv := (hv1 o' rfl)
        simp only [Option.map_some, Functor.map, Option.some.injEq] at he1
        rcases convM_eq he1 with ⟨ys, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hA' : mapG S (F - st1.slack) g (kvs.map NCBOR.forgetP) = some (.ok (ys.map NCBOR.forgetP)) := by
            simp only [Functor.map, Option.map_eq_some_iff] at hv
            obtain ⟨-, x, h1, h2⟩ := hv
            cases x <;> simp_all [MapOut.withLen, convM, MapOutM.forget]
          have hys := hv.1 _ rfl
          by_cases hl : ys.length < kvs.length
          · simp only [hl, ite_true] at h
            obtain ⟨hI2, hs2, he2, hv2⟩ := ih (lo - 1) (Occ.dec allow) ys hys st1 r st' hI1 h
            refine ⟨hI2, Nat.le_trans hs2 hs1, by simp only [] at he2 ⊢; rw [he2, hunf, hA]; simp [hl], fun a ha' => ?_⟩
            obtain ⟨hq', hr⟩ := hv2 a ha'
            refine ⟨hq', ?_⟩
            simp only [] at hr ⊢
            rw [hunf, mapG_le hA' (show F - st1.slack ≤ F - st'.slack by omega)]
            simpa [hl] using hr
          · simp only [hl, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨hI1, hs1, by simp [hunf, hA, hl, MapOut.withLen, convM, MapOutM.forget], fun a ha' => ?_⟩
            cases ha'
            exact ⟨fun p hp => by cases hp; exact hkvs,
              by simp [hunf, hA', hl, MapOut.withLen, convM, MapOutM.forget]⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hA' : mapG S (F - st1.slack) g (kvs.map NCBOR.forgetP) = some .fail := by
            simp only [Functor.map, Option.map_eq_some_iff] at hv
            obtain ⟨-, x, h1, h2⟩ := hv
            cases x <;> simp_all [MapOut.withLen, convM, MapOutM.forget]
          refine ⟨hI1, hs1, by simp [hunf, hA, hdone 0], fun a ha' => ?_⟩
          cases ha'
          exact ⟨hq, by simp [hunf, hA', hdone 0]⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hA' : mapG S (F - st1.slack) g (kvs.map NCBOR.forgetP) = some .cut := by
            simp only [Functor.map, Option.map_eq_some_iff] at hv
            obtain ⟨-, x, h1, h2⟩ := hv
            cases x <;> simp_all [MapOut.withLen, convM, MapOutM.forget]
          refine ⟨hI1, hs1, by simp [hunf, hA, MapOut.withLen, convM, MapOutM.forget], fun a ha' => ?_⟩
          cases ha'
          exact ⟨fun _ hr => (nomatch hr), by simp [hunf, hA', MapOut.withLen, convM, MapOutM.forget]⟩

theorem succ_sub_slack {s fuel : Nat} (h : s ≤ fuel) : fuel + 1 - s = fuel - s + 1 := by omega

/-- An outcome that doesn't depend on fuel, once there is some. -/
theorem leaf_spec {S E} {st : Memo} {fuel : Nat} {ref : Nat → Option β} {x : α} {conv : α → β}
    {Q : α → Prop} (hI : Memo.Inv S E st) (hQ : Q x) (href : ∀ k, ref (k + 1) = some (conv x)) :
    Memo.Inv S E (st.lower fuel) ∧ (st.lower fuel).slack ≤ st.slack ∧ (some x).map conv = ref (fuel + 1) ∧
      ∀ a, some x = some a → Q a ∧ ref (fuel + 1 - (st.lower fuel).slack) = some (conv a) := by
  refine ⟨hI.lower _, Nat.min_le_left _ _, by simp [href], fun a ha => ?_⟩
  cases ha
  refine ⟨hQ, ?_⟩
  rw [succ_sub_slack (show (st.lower fuel).slack ≤ fuel from Nat.min_le_right _ _), href]


theorem leafT {S E} {st : Memo} {fuel : Nat} {t : Ty} {v : CBOR} {x : Bool} (hI : Memo.Inv S E st)
    (href : ∀ k, checkTy S (k + 1) t v = some x) :
    Memo.Inv S E (st.lower fuel) ∧ (st.lower fuel).slack ≤ st.slack ∧
      (some x).map id = (fun j => checkTy S j t v) (fuel + 1) ∧
      ∀ a, some x = some a → (fun _ => True) a ∧
        (fun j => checkTy S j t v) (fuel + 1 - (st.lower fuel).slack) = some (id a) :=
  leaf_spec (ref := fun j => checkTy S j t v) (conv := id) (Q := fun _ => True) hI trivial href
theorem good_not_array {E} {n : NCBOR} (hn : NCBOR.Good E n) (h : ∀ i v xs, n ≠ .array i v xs) :
    ∀ xs, n.forget ≠ .array xs := by
  intro xs he
  cases hn with
  | leaf _ hl => simp [NCBOR.forget] at he; subst he; simp [CBOR.isLeaf] at hl
  | array => exact h _ _ _ rfl
  | map _ hv => simp [NCBOR.forget] at he; rw [he] at hv; cases hv
  | tag _ hv => simp [NCBOR.forget] at he; rw [he] at hv; cases hv

theorem good_not_map {E} {n : NCBOR} (hn : NCBOR.Good E n) (h : ∀ i v kvs, n ≠ .map i v kvs) :
    ∀ kvs, n.forget ≠ .map kvs := by
  intro kvs he
  cases hn with
  | leaf _ hl => simp [NCBOR.forget] at he; subst he; simp [CBOR.isLeaf] at hl
  | array _ hv => simp [NCBOR.forget] at he; rw [he] at hv; cases hv
  | map => exact h _ _ _ rfl
  | tag _ hv => simp [NCBOR.forget] at he; rw [he] at hv; cases hv

theorem good_not_tag {E} {n : NCBOR} (hn : NCBOR.Good E n) (h : ∀ i v m w, n ≠ .tag i v m w) :
    ∀ m w, n.forget ≠ .tag m w := by
  intro m w he
  cases hn with
  | leaf _ hl => simp [NCBOR.forget] at he; subst he; simp [CBOR.isLeaf] at hl
  | array _ hv => simp [NCBOR.forget] at he; rw [he] at hv; cases hv
  | map _ hv => simp [NCBOR.forget] at he; rw [he] at hv; cases hv
  | tag => exact h _ _ _ _ rfl

theorem memo_spec (S : Schema) (isRec : Ty → Bool) : ∀ (fuel : Nat) (E : Nat → Option CBOR),
    (∀ t n, NCBOR.Good E n → Spec (Memo.Inv S E) (checkTyM S.lookup isRec fuel t n)
        (fun j => checkTy S j t n.forget) id (fun _ => True) fuel) ∧
    (∀ g xs, (∀ x ∈ xs, NCBOR.Good E x) → Spec (Memo.Inv S E) (arrGM S.lookup isRec fuel g xs xs.length)
        (fun j => withLen <$> arrG S j g (xs.map NCBOR.forget)) convA (QA E) fuel) ∧
    (∀ g kvs, GoodP E kvs → Spec (Memo.Inv S E) (mapGM S.lookup isRec fuel g kvs kvs.length)
        (fun j => MapOut.withLen <$> mapG S j g (kvs.map NCBOR.forgetP)) convM (QM E) fuel)
  | 0, E => by
    refine ⟨fun t n _ st r st' hI h => ?_, fun g xs _ st r st' hI h => ?_, fun g kvs _ st r st' hI h => ?_⟩
    all_goals
      simp only [checkTyM, arrGM, mapGM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hI, Nat.le_refl _, by simp [checkTy, arrG, mapG], by simp⟩
  | fuel + 1, E => by
    have ih := memo_spec S isRec fuel
    refine ⟨fun t n hn st r st' hI h => ?_, fun g xs hxs st r st' hI h => ?_, fun g kvs hkvs st r st' hI h => ?_⟩
    · have hI0 := hI.lower fuel
      have hs0 : (st.lower fuel).slack ≤ fuel := Nat.min_le_right _ _
      have hs0' : (st.lower fuel).slack ≤ st.slack := Nat.min_le_left _ _
      cases t
      case ref name args =>
        simp only [checkTyM, typeIn_lookup] at h
        cases hty : S.type? name args with
        | none =>
          simp only [hty, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leafT hI ?_
          intro k; simp [checkTy, hty]
        | some t =>
          simp only [hty] at h
          obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).1 t n hn _ r st' hI0 h
          refine ⟨hI1, by omega, by simp [checkTy, hty, he1], fun a ha => ⟨trivial, ?_⟩⟩
          simp only [] at hv1 ⊢
          rw [succ_sub_slack (by omega)]; simpa [checkTy, hty] using (hv1 a ha).2
      case alt a b =>
        simp only [checkTyM] at h
        rcases ha : checkTyM S.lookup isRec fuel a n (st.lower fuel) with ⟨ra, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).1 a n hn _ ra st1 hI0 ha
        rw [ha] at h
        simp only at he1
        cases ra with
        | none =>
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨hI1, by omega, by simp [checkTy, ← he1], by simp⟩
        | some ba =>
          have hva := (hv1 ba rfl).2
          simp only [Option.map_some, id] at he1 hva
          cases ba with
          | true =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨hI1, by omega, by simp [checkTy, ← he1], fun a' ha' => ⟨trivial, ?_⟩⟩
            cases ha'
            simp only []; rw [succ_sub_slack (by omega)]; simp [checkTy, hva]
          | false =>
            simp only at h
            obtain ⟨hI2, hs2, he2, hv2⟩ := (ih E).1 b n hn _ r st' hI1 h
            refine ⟨hI2, by omega, by simp [checkTy, ← he1]; simpa using he2, fun a' ha' => ⟨trivial, ?_⟩⟩
            have hvb := (hv2 a' ha').2
            simp only [] at hvb ⊢
            rw [succ_sub_slack (by omega)]
            simp [checkTy, checkTy_le hva (show fuel - st1.slack ≤ fuel - st'.slack by omega), hvb]
      case and a b =>
        simp only [checkTyM] at h
        rcases ha : checkTyM S.lookup isRec fuel a n (st.lower fuel) with ⟨ra, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).1 a n hn _ ra st1 hI0 ha
        rw [ha] at h
        simp only at he1
        cases ra with
        | none =>
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨hI1, by omega, by simp [checkTy, ← he1], by simp⟩
        | some ba =>
          have hva := (hv1 ba rfl).2
          simp only [Option.map_some, id] at he1 hva
          cases ba with
          | false =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨hI1, by omega, by simp [checkTy, ← he1], fun a' ha' => ⟨trivial, ?_⟩⟩
            cases ha'
            simp only []; rw [succ_sub_slack (by omega)]; simp [checkTy, hva]
          | true =>
            simp only at h
            obtain ⟨hI2, hs2, he2, hv2⟩ := (ih E).1 b n hn _ r st' hI1 h
            refine ⟨hI2, by omega, by simp [checkTy, ← he1]; simpa using he2, fun a' ha' => ⟨trivial, ?_⟩⟩
            have hvb := (hv2 a' ha').2
            simp only [] at hvb ⊢
            rw [succ_sub_slack (by omega)]
            simp [checkTy, checkTy_le hva (show fuel - st1.slack ≤ fuel - st'.slack by omega), hvb]
      case param i =>
        simp only [checkTyM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine leafT hI ?_
        intro k; simp [checkTy]
      case bitsOf ctl =>
        simp only [checkTyM] at h
        obtain ⟨hI1, hs1, he1, hv1⟩ := pureAt_spec S E (fuel + 1) (.bitsOf ctl) n.forget _ r st' hI0 h
        exact ⟨hI1, by omega, he1, hv1⟩
      case tagIn num t =>
        cases n
        case tag i v m w =>
          cases hn with
          | tag hi hv hw =>
            subst hv
            simp only [checkTyM] at h
            by_cases hp : primMatch num (.uint m)
            · simp only [hp, ite_true] at h
              obtain ⟨hI1, hs1, he1, hv1⟩ := checkAt_spec S E isRec fuel t _
                (fun n hn => (ih E).1 t n hn) w hw _ r st' hI0 h
              refine ⟨hI1, by omega, by simpa [checkTy, NCBOR.forget, hp] using he1, fun a ha => ⟨trivial, ?_⟩⟩
              have := (hv1 a ha).2
              simp only [] at this ⊢
              rw [succ_sub_slack (by omega)]
              simpa [checkTy, NCBOR.forget, hp] using this
            · simp only [hp, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine leafT hI ?_
              intro k; simp [checkTy, NCBOR.forget, hp]
        all_goals
          simp only [checkTyM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leafT hI ?_
          intro k
          have := good_not_tag hn (by simp)
          cases hf : NCBOR.forget _ <;> simp_all [checkTy]
      case array g =>
        cases n
        case array i v xs =>
          cases hn with
          | array hi hv hxs =>
            subst hv
            simp only [checkTyM] at h
            rcases har : arrGM S.lookup isRec fuel g xs xs.length (st.lower fuel) with ⟨ra, st1⟩
            obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.1 g xs hxs _ ra st1 hI0 har
            rw [har] at h
            simp only at he1 hv1
            cases hA : arrG S fuel g (xs.map NCBOR.forget) with
            | none =>
              cases ra with
              | some _ => simp [hA] at he1
              | none =>
                simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨hI1, by omega, by simp [checkTy, NCBOR.forget, hA], by simp⟩
            | some o =>
              cases ra with
              | none => simp [hA] at he1
              | some o' =>
                simp only [hA, Option.map_some, Functor.map, Option.some.injEq] at he1
                have hA' : arrG S (fuel - st1.slack) g (xs.map NCBOR.forget) = some o := by
                  have := (hv1 o' rfl).2
                  rw [he1] at this
                  simp only [Functor.map, Option.map_eq_some_iff] at this
                  obtain ⟨o2, h2, h3⟩ := this
                  cases o2 <;> cases o <;> simp_all [withLen]
                have hlift := arrG_le hA' (show fuel - st1.slack ≤ fuel - st1.slack by omega)
                rcases convA_eq he1 with ⟨rfl, rfl⟩ | ⟨ys, rfl, rfl⟩
                · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  refine ⟨hI1, by omega, by simp [checkTy, NCBOR.forget, hA, arrDone], fun a ha => ⟨trivial, ?_⟩⟩
                  cases ha
                  simp only []; rw [succ_sub_slack (by omega)]; simp [checkTy, NCBOR.forget, hA', arrDone]
                · cases ys with
                  | nil =>
                    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                    refine ⟨hI1, by omega, by simp [checkTy, NCBOR.forget, hA, arrDone], fun a ha => ⟨trivial, ?_⟩⟩
                    cases ha
                    simp only []; rw [succ_sub_slack (by omega)]; simp [checkTy, NCBOR.forget, hA', arrDone]
                  | cons y ys =>
                    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                    refine ⟨hI1, by omega, by simp [checkTy, NCBOR.forget, hA, arrDone], fun a ha => ⟨trivial, ?_⟩⟩
                    cases ha
                    simp only []; rw [succ_sub_slack (by omega)]; simp [checkTy, NCBOR.forget, hA', arrDone]
        all_goals
          simp only [checkTyM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leafT hI ?_
          intro k
          have := good_not_array hn (by simp)
          cases hf : NCBOR.forget _ <;> simp_all [checkTy]
      case map g =>
        cases n
        case map i v kvs =>
          cases hn with
          | map hi hv hk hv' =>
            subst hv
            have hkvs : GoodP E kvs := fun q hq => ⟨hk q hq, hv' q hq⟩
            simp only [checkTyM] at h
            rcases hmr : mapGM S.lookup isRec fuel g kvs kvs.length (st.lower fuel) with ⟨ra, st1⟩
            obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.2 g kvs hkvs _ ra st1 hI0 hmr
            rw [hmr] at h
            simp only at he1 hv1
            cases hA : mapG S fuel g (kvs.map NCBOR.forgetP) with
            | none =>
              cases ra with
              | some _ => simp [hA] at he1
              | none =>
                simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨hI1, by omega, by simp [checkTy, NCBOR.forget, hA], by simp⟩
            | some o =>
              cases ra with
              | none => simp [hA] at he1
              | some o' =>
                simp only [hA, Option.map_some, Functor.map, Option.some.injEq] at he1
                have hA' : mapG S (fuel - st1.slack) g (kvs.map NCBOR.forgetP) = some o := by
                  have := (hv1 o' rfl).2
                  rw [he1] at this
                  simp only [Functor.map, Option.map_eq_some_iff] at this
                  obtain ⟨o2, h2, h3⟩ := this
                  cases o2 <;> cases o <;> simp_all [MapOut.withLen]
                have hdone : o'.1.done = o.done := by
                  rcases convM_eq he1 with ⟨ys, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · cases ys <;> rfl
                  · rfl
                  · rfl
                simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                refine ⟨hI1, by omega, by simp [checkTy, NCBOR.forget, hA, hdone], fun a ha => ⟨trivial, ?_⟩⟩
                cases ha
                simp only []; rw [succ_sub_slack (by omega)]; simp [checkTy, NCBOR.forget, hA', hdone]
        all_goals
          simp only [checkTyM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leafT hI ?_
          intro k
          have := good_not_map hn (by simp)
          cases hf : NCBOR.forget _ <;> simp_all [checkTy]
      case cborOf inner seq =>
        simp only [checkTyM] at h
        cases hb : n.forget
        case bytes b =>
          simp only [hb] at h
          cases hd : CBOR.decodeContent seq b with
          | none =>
            simp only [hd, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine leafT hI ?_
            intro k; simp [checkTy, hd]
          | some w =>
            simp only [hd] at h
            by_cases hw : w.distinct = true
            · simp only [hw, ite_true] at h
              by_cases hr : isRec inner = true
              · simp only [hr, ite_true] at h
                obtain ⟨E', hgood, hfor⟩ := number_good₀ w
                rcases hm : checkTyM S.lookup isRec fuel inner (number w 0).1 { table := {}, slack := fuel }
                  with ⟨r1, st1⟩
                obtain ⟨-, hs1, he1, hv1⟩ := (ih E').1 inner _ hgood _ r1 st1
                  (fun i l hl => by simp at hl) hm
                rw [hm] at h
                simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                simp only [hfor] at he1 hv1 hs1
                refine ⟨hI0.lower _, by simp only [Memo.lower]; omega, by simp [checkTy, hd, hw, he1],
                  fun a ha => ⟨trivial, ?_⟩⟩
                have := (hv1 a ha).2
                simp only [] at this ⊢
                rw [succ_sub_slack (by simp only [Memo.lower]; omega)]
                simp only [checkTy, hd, hw, ite_true]
                exact checkTy_le this (by simp only [Memo.lower]; omega)
              · simp only [hr, Bool.false_eq_true, ite_false] at h
                obtain ⟨hI1, hs1, he1, hv1⟩ := pureAt_spec S E fuel inner w _ r st' hI0 h
                refine ⟨hI1, by omega, by simp [checkTy, hd, hw]; simpa using he1, fun a ha => ⟨trivial, ?_⟩⟩
                have := (hv1 a ha).2
                simp only [] at this ⊢
                rw [succ_sub_slack (by omega)]
                simpa [checkTy, hd, hw] using this
            · simp only [hw, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine leafT hI ?_
              intro k; simp [checkTy, hd, hw]
        all_goals
          simp only [hb, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leafT hI ?_
          intro k; simp [checkTy]
      all_goals
        simp only [checkTyM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine leafT hI ?_
        intro k; simp [checkTy]
    · have hI0 := hI.lower fuel
      have hs0 : (st.lower fuel).slack ≤ fuel := Nat.min_le_right _ _
      have hs0' : (st.lower fuel).slack ≤ st.slack := Nat.min_le_left _ _
      cases g
      case empty =>
        simp only [arrGM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine leaf_spec (ref := fun j => withLen <$> arrG S j .empty (xs.map NCBOR.forget)) (conv := convA)
          (Q := QA E) hI (fun p hp => by cases hp; exact hxs) ?_
        intro k; simp [arrG, withLen, convA]
      case entry o t =>
        simp only [arrGM] at h
        rcases hr : arrRepsM (checkAt S.lookup isRec fuel t (checkTyM S.lookup isRec fuel t)) 0 o.hi xs
          (st.lower fuel) with ⟨rr, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := arrRepsM_spec S E (t := t) (F := fuel)
          (fun x hx => checkAt_spec S E isRec fuel t _ (fun n hn => (ih E).1 t n hn) x hx)
          xs 0 o.hi hxs _ rr st1 hI0 hr
        rw [hr] at h
        simp only [arrRepsGo_eq] at he1 hv1
        cases hR : arrReps (checkTy S fuel t) o.hi (xs.map NCBOR.forget) with
        | none =>
          rw [hR] at he1
          cases rr with
          | some _ => simp at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [arrG, hR], by simp⟩
        | some p =>
          obtain ⟨k, rest'⟩ := p
          rw [hR] at he1
          cases rr with
          | none => simp at he1
          | some q =>
            obtain ⟨k', rest⟩ := q
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at he1
            obtain ⟨rfl, rfl⟩ := he1
            have hlen := arrReps_length hR
            simp only [List.length_map] at hlen
            obtain ⟨hq, hv⟩ := hv1 _ rfl
            have hR' : arrReps (checkTy S (fuel - st1.slack) t) o.hi (xs.map NCBOR.forget) =
                some (k', rest.map NCBOR.forget) := by
              cases hx : arrReps (checkTy S (fuel - st1.slack) t) o.hi (xs.map NCBOR.forget) with
              | none => simp [hx] at hv
              | some p => obtain ⟨a, b⟩ := p; simp_all
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨hI1, by omega, ?_, fun a ha => ?_⟩
            · simp only [Option.map_some, arrG, hR, Option.bind_eq_bind, Option.bind_some, Functor.map]
              split <;> simp [withLen, convA] <;> omega
            · cases ha
              refine ⟨fun p hp => ?_, ?_⟩
              · split at hp
                · cases hp; exact hq
                · cases hp
              · simp only []
                rw [succ_sub_slack (by omega)]
                simp only [arrG, hR', Option.bind_eq_bind, Option.bind_some, Functor.map]
                split <;> simp [withLen, convA] <;> omega
      case kv o _ t _ =>
        simp only [arrGM] at h
        rcases hr : arrRepsM (checkAt S.lookup isRec fuel t (checkTyM S.lookup isRec fuel t)) 0 o.hi xs
          (st.lower fuel) with ⟨rr, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := arrRepsM_spec S E (t := t) (F := fuel)
          (fun x hx => checkAt_spec S E isRec fuel t _ (fun n hn => (ih E).1 t n hn) x hx)
          xs 0 o.hi hxs _ rr st1 hI0 hr
        rw [hr] at h
        simp only [arrRepsGo_eq] at he1 hv1
        cases hR : arrReps (checkTy S fuel t) o.hi (xs.map NCBOR.forget) with
        | none =>
          rw [hR] at he1
          cases rr with
          | some _ => simp at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [arrG, hR], by simp⟩
        | some p =>
          obtain ⟨k, rest'⟩ := p
          rw [hR] at he1
          cases rr with
          | none => simp at he1
          | some q =>
            obtain ⟨k', rest⟩ := q
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at he1
            obtain ⟨rfl, rfl⟩ := he1
            have hlen := arrReps_length hR
            simp only [List.length_map] at hlen
            obtain ⟨hq, hv⟩ := hv1 _ rfl
            have hR' : arrReps (checkTy S (fuel - st1.slack) t) o.hi (xs.map NCBOR.forget) =
                some (k', rest.map NCBOR.forget) := by
              cases hx : arrReps (checkTy S (fuel - st1.slack) t) o.hi (xs.map NCBOR.forget) with
              | none => simp [hx] at hv
              | some p => obtain ⟨a, b⟩ := p; simp_all
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨hI1, by omega, ?_, fun a ha => ?_⟩
            · simp only [Option.map_some, arrG, hR, Option.bind_eq_bind, Option.bind_some, Functor.map]
              split <;> simp [withLen, convA] <;> omega
            · cases ha
              refine ⟨fun p hp => ?_, ?_⟩
              · split at hp
                · cases hp; exact hq
                · cases hp
              · simp only []
                rw [succ_sub_slack (by omega)]
                simp only [arrG, hR', Option.bind_eq_bind, Option.bind_some, Functor.map]
                split <;> simp [withLen, convA] <;> omega
      case seq a b =>
        simp only [arrGM] at h
        rcases ha : arrGM S.lookup isRec fuel a xs xs.length (st.lower fuel) with ⟨ra, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.1 a xs hxs _ ra st1 hI0 ha
        rw [ha] at h
        simp only at he1 hv1
        cases hA : arrG S fuel a (xs.map NCBOR.forget) with
        | none =>
          cases ra with
          | some _ => simp [hA] at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [arrG, hA], by simp⟩
        | some o =>
          cases ra with
          | none => simp [hA] at he1
          | some o' =>
            simp only [hA, Option.map_some, Functor.map, Option.some.injEq] at he1
            have hA' : arrG S (fuel - st1.slack) a (xs.map NCBOR.forget) = some o := by
              have := (hv1 o' rfl).2
              rw [he1] at this
              simp only [Functor.map, Option.map_eq_some_iff] at this
              obtain ⟨o2, h2, h3⟩ := this
              cases o2 <;> cases o <;> simp_all [withLen]
            have hq := (hv1 o' rfl).1
            rcases convA_eq he1 with ⟨rfl, rfl⟩ | ⟨ys, rfl, rfl⟩
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine ⟨hI1, by omega, by simp [arrG, hA, convA, withLen], fun a ha => ?_⟩
              cases ha
              refine ⟨fun p hp => (by cases hp), ?_⟩
              simp only []; rw [succ_sub_slack (by omega)]; simp [arrG, hA', convA, withLen]
            · simp only at h
              have hys := hq _ rfl
              obtain ⟨hI2, hs2, he2, hv2⟩ := (ih E).2.1 b ys hys _ r st' hI1 h
              refine ⟨hI2, by omega, by simp only [] at he2 ⊢; rw [he2]; simp [arrG, hA], fun a' ha' => ?_⟩
              obtain ⟨hq2, hr2⟩ := hv2 a' ha'
              refine ⟨hq2, ?_⟩
              simp only [] at hr2 ⊢
              rw [succ_sub_slack (by omega)]
              simpa [arrG, arrG_le hA' (show fuel - st1.slack ≤ fuel - st'.slack by omega)] using hr2
      case alt a b =>
        simp only [arrGM] at h
        rcases ha : arrGM S.lookup isRec fuel a xs xs.length (st.lower fuel) with ⟨ra, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.1 a xs hxs _ ra st1 hI0 ha
        rw [ha] at h
        simp only at he1 hv1
        cases hA : arrG S fuel a (xs.map NCBOR.forget) with
        | none =>
          cases ra with
          | some _ => simp [hA] at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [arrG, hA], by simp⟩
        | some o =>
          cases ra with
          | none => simp [hA] at he1
          | some o' =>
            simp only [hA, Option.map_some, Functor.map, Option.some.injEq] at he1
            have hA' : arrG S (fuel - st1.slack) a (xs.map NCBOR.forget) = some o := by
              have := (hv1 o' rfl).2
              rw [he1] at this
              simp only [Functor.map, Option.map_eq_some_iff] at this
              obtain ⟨o2, h2, h3⟩ := this
              cases o2 <;> cases o <;> simp_all [withLen]
            have hq := (hv1 o' rfl).1
            rcases convA_eq he1 with ⟨rfl, rfl⟩ | ⟨ys, rfl, rfl⟩
            · simp only at h
              obtain ⟨hI2, hs2, he2, hv2⟩ := (ih E).2.1 b xs hxs _ r st' hI1 h
              refine ⟨hI2, by omega, by simp only [] at he2 ⊢; rw [he2]; simp [arrG, hA], fun a' ha' => ?_⟩
              obtain ⟨hq2, hr2⟩ := hv2 a' ha'
              refine ⟨hq2, ?_⟩
              simp only [] at hr2 ⊢
              rw [succ_sub_slack (by omega)]
              simpa [arrG, arrG_le hA' (show fuel - st1.slack ≤ fuel - st'.slack by omega)] using hr2
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine ⟨hI1, by omega, by simp [arrG, hA, convA, withLen], fun a ha => ?_⟩
              cases ha
              refine ⟨hq, ?_⟩
              simp only []; rw [succ_sub_slack (by omega)]; simp [arrG, hA', convA, withLen]
      case ref name args =>
        simp only [arrGM, groupIn_lookup] at h
        cases hg : S.group? name args with
        | none =>
          simp only [hg, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leaf_spec (ref := fun j => withLen <$> arrG S j (.ref name args) (xs.map NCBOR.forget))
            (conv := convA) (Q := QA E) hI (fun p hp => by cases hp) ?_
          intro k; simp [arrG, hg, withLen, convA]
        | some g =>
          simp only [hg] at h
          obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.1 g xs hxs _ r st' hI0 h
          refine ⟨hI1, by omega, by simp only [] at he1 ⊢; rw [he1]; simp [arrG, hg], fun a ha => ?_⟩
          obtain ⟨hq, hr⟩ := hv1 a ha
          refine ⟨hq, ?_⟩
          simp only [] at hr ⊢
          rw [succ_sub_slack (by omega)]; simpa [arrG, hg] using hr
      case rep o g =>
        simp only [arrGM] at h
        obtain ⟨hI1, hs1, he1, hv1⟩ := arrGRepsM_spec S E (g := g) (F := fuel)
          (fun ys hys => (ih E).2.1 g ys hys) (xs.length + 1) o.lo o.hi xs hxs _ r st' hI0 h
        refine ⟨hI1, by omega, by simp only [] at he1 ⊢; rw [he1]; simp [arrG], fun a ha => ?_⟩
        obtain ⟨hq, hr⟩ := hv1 a ha
        refine ⟨hq, ?_⟩
        simp only [] at hr ⊢
        rw [succ_sub_slack (by omega)]; simpa [arrG] using hr
    · have hI0 := hI.lower fuel
      have hs0 : (st.lower fuel).slack ≤ fuel := Nat.min_le_right _ _
      have hs0' : (st.lower fuel).slack ≤ st.slack := Nat.min_le_left _ _
      cases g
      case empty =>
        simp only [mapGM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine leaf_spec (ref := fun j => MapOut.withLen <$> mapG S j .empty (kvs.map NCBOR.forgetP))
          (conv := convM) (Q := QM E) hI (fun p hp => by cases hp; exact hkvs) ?_
        intro k; simp [mapG, MapOut.withLen, convM, MapOutM.forget]
      case entry o t =>
        simp only [mapGM, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine leaf_spec (ref := fun j => MapOut.withLen <$> mapG S j (.entry o t) (kvs.map NCBOR.forgetP))
          (conv := convM) (Q := QM E) hI (fun p hp => (nomatch hp)) ?_
        intro k; simp [mapG, MapOut.withLen, convM, MapOutM.forget]
      case kv o k v cut =>
        simp only [mapGM] at h
        rcases hr : mapRepsM (checkAt S.lookup isRec fuel k (checkTyM S.lookup isRec fuel k))
          (checkAt S.lookup isRec fuel v (checkTyM S.lookup isRec fuel v)) cut (kvs.length + 1) o.hi 0 [] kvs
          (st.lower fuel) with ⟨rr, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := mapRepsM_spec S E (tk := k) (tv := v) (cut := cut) (F := fuel)
          (fun x hx => checkAt_spec S E isRec fuel k _ (fun n hn => (ih E).1 k n hn) x hx)
          (fun x hx => checkAt_spec S E isRec fuel v _ (fun n hn => (ih E).1 v n hn) x hx)
          kvs (kvs.length + 1) o.hi 0 [] (fun _ h => nomatch h) hkvs _ rr st1 hI0 hr
        rw [hr] at h
        have hgo : ∀ j, mapRepsGo (checkTy S j k) (checkTy S j v) cut (kvs.length + 1) o.hi 0
            (([] : List (NCBOR × NCBOR)).map NCBOR.forgetP) (kvs.map NCBOR.forgetP) =
            mapReps (checkTy S j k) (checkTy S j v) cut ((kvs.map NCBOR.forgetP).length + 1) o.hi
              (kvs.map NCBOR.forgetP) := by
          intro j
          rw [List.map_nil, mapRepsGo_eq _ _ _ _ [] (by simp)]
          rcases mapReps (checkTy S j k) (checkTy S j v) cut (kvs.length + 1) o.hi (kvs.map NCBOR.forgetP)
            with _ | _ | ⟨_, _⟩ <;> simp
        simp only [hgo, List.length_map] at he1 hv1
        cases hR : mapReps (checkTy S fuel k) (checkTy S fuel v) cut (kvs.length + 1) o.hi
            (kvs.map NCBOR.forgetP) with
        | none =>
          rw [hR] at he1
          cases rr with
          | some _ => simp at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [mapG, hR], by simp⟩
        | some p =>
          rw [hR] at he1
          cases rr with
          | none => simp at he1
          | some q =>
            obtain ⟨hq, hv⟩ := hv1 _ rfl
            have hR' : mapReps (checkTy S (fuel - st1.slack) k) (checkTy S (fuel - st1.slack) v) cut
                (kvs.length + 1) o.hi (kvs.map NCBOR.forgetP) = some p := by
              rw [hv]; simp only [Option.map_some] at he1; rw [← he1]
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            simp only [Option.map_some, Option.some.injEq] at he1
            subst he1
            cases q with
            | none =>
              refine ⟨hI1, by omega, by simp [mapG, hR, repsOutM, repsOut, convM, MapOut.withLen, MapOutM.forget],
                fun a ha => ?_⟩
              cases ha
              refine ⟨fun p hp => by simp [repsOutM] at hp, ?_⟩
              simp only []; rw [succ_sub_slack (by omega)]
              simp [mapG, hR', repsOutM, repsOut, convM, MapOut.withLen, MapOutM.forget]
            | some q =>
              obtain ⟨n', rest⟩ := q
              simp only [Option.map_some] at hR hR'
              have hlen := mapReps_length hR
              simp only [List.length_map] at hlen
              have key : ∀ j, mapReps (checkTy S j k) (checkTy S j v) cut (kvs.length + 1) o.hi
                  (kvs.map NCBOR.forgetP) = some (some (n', rest.map NCBOR.forgetP)) →
                  (MapOut.withLen <$> mapG S (j + 1) (.kv o k v cut) (kvs.map NCBOR.forgetP)) =
                    some (convM (repsOutM o kvs.length (some (n', rest)))) := by
                intro j hj
                simp only [mapG, List.length_map, hj, Functor.map, Option.map_some, repsOut, repsOutM]
                split <;> simp [convM, MapOut.withLen, MapOutM.forget]
                all_goals omega
              refine ⟨hI1, by omega, by simp only []; rw [key fuel hR]; rfl, fun a ha => ?_⟩
              cases ha
              refine ⟨fun p hp => ?_, ?_⟩
              · simp only [repsOutM] at hp
                split at hp
                · simp at hp; subst hp; exact hq _ rfl
                · simp at hp
              · simp only []; rw [succ_sub_slack (by omega)]; exact key _ hR'
      case seq a b =>
        simp only [mapGM] at h
        rcases ha : mapGM S.lookup isRec fuel a kvs kvs.length (st.lower fuel) with ⟨ra, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.2 a kvs hkvs _ ra st1 hI0 ha
        rw [ha] at h
        simp only at he1 hv1
        cases hA : mapG S fuel a (kvs.map NCBOR.forgetP) with
        | none =>
          cases ra with
          | some _ => simp [hA] at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [mapG, hA], by simp⟩
        | some o =>
          cases ra with
          | none => simp [hA] at he1
          | some o' =>
            simp only [hA, Option.map_some, Functor.map, Option.some.injEq] at he1
            have hA' : mapG S (fuel - st1.slack) a (kvs.map NCBOR.forgetP) = some o := by
              have := (hv1 o' rfl).2
              rw [he1] at this
              simp only [Functor.map, Option.map_eq_some_iff] at this
              obtain ⟨o2, h2, h3⟩ := this
              cases o2 <;> cases o <;> simp_all [MapOut.withLen]
            have hq := (hv1 o' rfl).1
            rcases convM_eq he1 with ⟨ys, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only at h
              have hys := hq _ rfl
              obtain ⟨hI2, hs2, he2, hv2⟩ := (ih E).2.2 b ys hys _ r st' hI1 h
              refine ⟨hI2, by omega, by simp only [] at he2 ⊢; rw [he2]; simp [mapG, hA], fun a' ha' => ?_⟩
              obtain ⟨hq2, hr2⟩ := hv2 a' ha'
              refine ⟨hq2, ?_⟩
              simp only [] at hr2 ⊢
              rw [succ_sub_slack (by omega)]
              simpa [mapG, mapG_le hA' (show fuel - st1.slack ≤ fuel - st'.slack by omega)] using hr2
            all_goals
              simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine ⟨hI1, by omega, by simp [mapG, hA, convM, MapOut.withLen, MapOutM.forget], fun a ha => ?_⟩
              cases ha
              refine ⟨fun p hp => (nomatch hp), ?_⟩
              simp only []; rw [succ_sub_slack (by omega)]
              simp [mapG, hA', convM, MapOut.withLen, MapOutM.forget]
      case alt a b =>
        simp only [mapGM] at h
        rcases ha : mapGM S.lookup isRec fuel a kvs kvs.length (st.lower fuel) with ⟨ra, st1⟩
        obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.2 a kvs hkvs _ ra st1 hI0 ha
        rw [ha] at h
        simp only at he1 hv1
        cases hA : mapG S fuel a (kvs.map NCBOR.forgetP) with
        | none =>
          cases ra with
          | some _ => simp [hA] at he1
          | none =>
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI1, by omega, by simp [mapG, hA], by simp⟩
        | some o =>
          cases ra with
          | none => simp [hA] at he1
          | some o' =>
            simp only [hA, Option.map_some, Functor.map, Option.some.injEq] at he1
            have hA' : mapG S (fuel - st1.slack) a (kvs.map NCBOR.forgetP) = some o := by
              have := (hv1 o' rfl).2
              rw [he1] at this
              simp only [Functor.map, Option.map_eq_some_iff] at this
              obtain ⟨o2, h2, h3⟩ := this
              cases o2 <;> cases o <;> simp_all [MapOut.withLen]
            have hq := (hv1 o' rfl).1
            rcases convM_eq he1 with ⟨ys, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine ⟨hI1, by omega, by simp [mapG, hA, convM, MapOut.withLen, MapOutM.forget], fun a ha => ?_⟩
              cases ha
              refine ⟨hq, ?_⟩
              simp only []; rw [succ_sub_slack (by omega)]
              simp [mapG, hA', convM, MapOut.withLen, MapOutM.forget]
            · simp only at h
              obtain ⟨hI2, hs2, he2, hv2⟩ := (ih E).2.2 b kvs hkvs _ r st' hI1 h
              refine ⟨hI2, by omega, by simp only [] at he2 ⊢; rw [he2]; simp [mapG, hA], fun a' ha' => ?_⟩
              obtain ⟨hq2, hr2⟩ := hv2 a' ha'
              refine ⟨hq2, ?_⟩
              simp only [] at hr2 ⊢
              rw [succ_sub_slack (by omega)]
              simpa [mapG, mapG_le hA' (show fuel - st1.slack ≤ fuel - st'.slack by omega)] using hr2
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine ⟨hI1, by omega, by simp [mapG, hA, convM, MapOut.withLen, MapOutM.forget], fun a ha => ?_⟩
              cases ha
              refine ⟨fun p hp => (nomatch hp), ?_⟩
              simp only []; rw [succ_sub_slack (by omega)]
              simp [mapG, hA', convM, MapOut.withLen, MapOutM.forget]
      case ref name args =>
        simp only [mapGM, groupIn_lookup] at h
        cases hg : S.group? name args with
        | none =>
          simp only [hg, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine leaf_spec (ref := fun j => MapOut.withLen <$> mapG S j (.ref name args) (kvs.map NCBOR.forgetP))
            (conv := convM) (Q := QM E) hI (fun p hp => (nomatch hp)) ?_
          intro k; simp [mapG, hg, MapOut.withLen, convM, MapOutM.forget]
        | some g =>
          simp only [hg] at h
          obtain ⟨hI1, hs1, he1, hv1⟩ := (ih E).2.2 g kvs hkvs _ r st' hI0 h
          refine ⟨hI1, by omega, by simp only [] at he1 ⊢; rw [he1]; simp [mapG, hg], fun a ha => ?_⟩
          obtain ⟨hq, hr⟩ := hv1 a ha
          refine ⟨hq, ?_⟩
          simp only [] at hr ⊢
          rw [succ_sub_slack (by omega)]; simpa [mapG, hg] using hr
      case rep o g =>
        simp only [mapGM] at h
        obtain ⟨hI1, hs1, he1, hv1⟩ := mapGRepsM_spec S E (g := g) (F := fuel)
          (fun ys hys => (ih E).2.2 g ys hys) (kvs.length + 1) o.lo o.hi kvs hkvs _ r st' hI0 h
        refine ⟨hI1, by omega, by simp only [] at he1 ⊢; rw [he1]; simp [mapG], fun a ha => ?_⟩
        obtain ⟨hq, hr⟩ := hv1 a ha
        refine ⟨hq, ?_⟩
        simp only [] at hr ⊢
        rw [succ_sub_slack (by omega)]; simpa [mapG] using hr

/-- The remembering checker gives `checkTy`'s outcome, so compiled code may run
it in place of `checkTy`. -/
@[csimp] theorem checkTy_eq_memo : @checkTy = @checkTyMemo := by
  funext S fuel t v
  have hl : (fun n => S.index[n]?) = S.lookup := funext (Schema.index_get S)
  simp only [checkTyMemo, hl]
  split
  · exact ((checkTyN_eq S fuel).1 ▸ rfl)
  · obtain ⟨E, hg, hf⟩ := number_good₀ v
    rcases hm : checkTyM S.lookup (Ty.reaches S.recursive) fuel t (number v 0).1 { table := {}, slack := fuel }
      with ⟨r, st'⟩
    obtain ⟨-, -, he, -⟩ := (memo_spec S (Ty.reaches S.recursive) fuel E).1 t _ hg _ r st'
      (fun i l hl => by simp at hl) hm
    simpa [hf] using he.symm

end Cwtch
