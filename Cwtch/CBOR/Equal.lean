import Std.Data.HashSet
import Cwtch.CBOR.Float

/-!
# Equality of data items

When two data items are the same item: as `.eq` and `.ne` compare them
(RFC 8610 §3.8.6), and as map keys must differ (RFC 8949 §5.6). This is about
CBOR alone, so the encoding layer can use it as well as the semantics.
-/

namespace Cwtch

/-- Whether two data items are equal as items nested in arrays, maps and tags
are (RFC 8610 §3.8.6): numbers if their values are and both are integers or
both floats; arrays pairwise, in order; maps by their pairs, in any order;
tags by number and content. `fuel` bounds the depth. -/
def CBOR.eqNested : Nat → CBOR → CBOR → Bool
  | 0, _, _ => false
  | fuel + 1, a, b => match a, b with
    | .uint x, .uint y | .nint x, .nint y => x == y
    | .float w x, .float w' y => (w.value x).compare (w'.value y) == some .eq
    | .bytes x, .bytes y => x == y
    | .text x, .text y => x == y
    | .bool x, .bool y => x == y
    | .null, .null | .undefined, .undefined => true
    | .simple x, .simple y => x == y
    | .array xs, .array ys =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => CBOR.eqNested fuel x y
    | .map ps, .map qs =>
      ps.length == qs.length &&
        ps.all fun (k, v) => qs.any fun (k', v') => CBOR.eqNested fuel k k' && CBOR.eqNested fuel v v'
    | .tag n x, .tag m y => n == m && CBOR.eqNested fuel x y
    | _, _ => false

/-! ### Atomic items

Most map keys are atomic: integers, strings and simple values. Two of those
are equal exactly when they are the same value, so they can be looked up in a
hash set or map, instead of being compared with every other key. -/

/-- A data item with no parts and no float in it, as a hashable value: two such
items are equal, as `eqNested` compares them, exactly when their keys are. -/
inductive CBOR.AtomKey where
  | uint (n : Nat)
  | nint (n : Nat)
  | bytes (b : List UInt8)
  | text (s : String)
  | bool (b : Bool)
  | null
  | undefined
  | simple (n : Nat)
  deriving DecidableEq, Hashable

/-- The `AtomKey` of an item, unless it is a float, an array, a map or a tag. -/
def CBOR.atomKey? : CBOR → Option CBOR.AtomKey
  | .uint n => some (.uint n)
  | .nint n => some (.nint n)
  | .bytes b => some (.bytes b)
  | .text s => some (.text s)
  | .bool b => some (.bool b)
  | .null => some .null
  | .undefined => some .undefined
  | .simple n => some (.simple n)
  | _ => none

/-- An atomic item is never equal to one that isn't. -/
theorem CBOR.eqNested_atom_none {fuel : Nat} {a b : CBOR} {x : CBOR.AtomKey}
    (ha : a.atomKey? = some x) (hb : b.atomKey? = none) :
    CBOR.eqNested fuel a b = false ∧ CBOR.eqNested fuel b a = false := by
  cases fuel with
  | zero => simp [CBOR.eqNested]
  | succ f => cases a <;> cases b <;> simp_all [CBOR.atomKey?, CBOR.eqNested]

/-- Two atomic items are equal when their `AtomKey`s are. -/
theorem CBOR.eqNested_atom {fuel : Nat} {a b : CBOR} {x y : CBOR.AtomKey}
    (ha : a.atomKey? = some x) (hb : b.atomKey? = some y) :
    CBOR.eqNested (fuel + 1) a b = decide (x = y) := by
  cases a <;> cases b <;> simp [CBOR.atomKey?] at ha hb <;> subst ha hb <;>
    simp [CBOR.eqNested, Bool.beq_eq_decide_eq]


/-! ### Comparing maps quickly (ADR 0003)

`eqNested` looks for each entry of one map among all the entries of the
other. `eqNestedFast` looks up the atomic keys in a hash map instead. -/

/-- The values of the entries of `qs` with an atomic key, by key, in order. -/
def CBOR.valuesByKey (qs : List (CBOR × CBOR)) : Std.HashMap CBOR.AtomKey (List CBOR) :=
  qs.foldr (fun (k, v) m => match k.atomKey? with
    | some x => m.insert x (v :: m.getD x [])
    | none => m) ∅

theorem CBOR.valuesByKey_getD (qs : List (CBOR × CBOR)) (x : CBOR.AtomKey) :
    (CBOR.valuesByKey qs).getD x [] = (qs.filter (·.1.atomKey? == some x)).map (·.2) := by
  induction qs with
  | nil => simp [CBOR.valuesByKey]
  | cons kv qs ih =>
    obtain ⟨k, v⟩ := kv
    simp only [CBOR.valuesByKey, List.foldr_cons] at ih ⊢
    cases hk : k.atomKey? with
    | none => simp [hk, ih]
    | some y =>
      simp only [Std.HashMap.getD_insert, beq_iff_eq, ih, List.filter_cons, hk]
      by_cases h : y = x <;> simp [h, ih]

/-- Whether every entry of `ps` is in `qs`, keys and values compared with `eq`.
Unless `slow`, atomic keys are looked up by `valuesByKey`, which is right when
`eq` compares atomic items as `eqNested` does (`pairsIn_eq`). -/
def CBOR.pairsIn (eq : CBOR → CBOR → Bool) (slow : Bool) (ps qs : List (CBOR × CBOR)) : Bool :=
  if slow || qs.length ≤ 8 then ps.all fun (k, v) => qs.any fun (k', v') => eq k k' && eq v v'
  else
    let byKey := CBOR.valuesByKey qs
    let others := qs.filter (·.1.atomKey?.isNone)
    ps.all fun (k, v) => match k.atomKey? with
      | some x => (byKey.getD x []).any (eq v)
      | none => others.any fun (k', v') => eq k k' && eq v v'

theorem CBOR.pairsIn_eq (eq : CBOR → CBOR → Bool) (slow : Bool) (ps qs : List (CBOR × CBOR))
    (hatom : slow = false → ∀ a b x y, a.atomKey? = some x → b.atomKey? = some y → eq a b = decide (x = y))
    (hnone : slow = false → ∀ a b x, a.atomKey? = some x → b.atomKey? = none → eq a b = false ∧ eq b a = false) :
    CBOR.pairsIn eq slow ps qs = ps.all fun (k, v) => qs.any fun (k', v') => eq k k' && eq v v' := by
  unfold CBOR.pairsIn
  split
  · rfl
  · rename_i h
    have hs : slow = false := by simp_all
    simp only
    congr 1
    funext ⟨k, v⟩
    cases hk : k.atomKey? with
    | some x =>
      simp only [CBOR.valuesByKey_getD, List.any_map, List.any_filter]
      congr 1
      funext ⟨k', v'⟩
      cases hk' : k'.atomKey? with
      | none => simp [(hnone hs k k' x hk hk').1]
      | some y =>
        rw [hatom hs k k' x y hk hk']
        by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
    | none =>
      simp only [List.any_filter]
      congr 1
      funext ⟨k', v'⟩
      cases hk' : k'.atomKey? with
      | none => simp
      | some y => simp [(hnone hs k' k y hk' hk).2]

/-- `eqNested`, with maps compared by `pairsIn`. -/
def CBOR.eqNestedFast : Nat → CBOR → CBOR → Bool
  | 0, _, _ => false
  | fuel + 1, a, b => match a, b with
    | .uint x, .uint y | .nint x, .nint y => x == y
    | .float w x, .float w' y => (w.value x).compare (w'.value y) == some .eq
    | .bytes x, .bytes y => x == y
    | .text x, .text y => x == y
    | .bool x, .bool y => x == y
    | .null, .null | .undefined, .undefined => true
    | .simple x, .simple y => x == y
    | .array xs, .array ys =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => CBOR.eqNestedFast fuel x y
    | .map ps, .map qs =>
      ps.length == qs.length && CBOR.pairsIn (CBOR.eqNestedFast fuel) (fuel == 0) ps qs
    | .tag n x, .tag m y => n == m && CBOR.eqNestedFast fuel x y
    | _, _ => false

@[csimp] theorem CBOR.eqNested_eq_fast : @CBOR.eqNested = @CBOR.eqNestedFast := by
  funext fuel
  induction fuel with
  | zero => funext a b; simp [CBOR.eqNested, CBOR.eqNestedFast]
  | succ f ih =>
    funext a b
    cases a <;> cases b <;> simp only [CBOR.eqNested, CBOR.eqNestedFast, ← ih]
    rename_i ps qs
    rw [CBOR.pairsIn_eq]
    · intro hf a b x y ha hb
      cases f with
      | zero => simp at hf
      | succ f => exact CBOR.eqNested_atom ha hb
    · intro _ a b x ha hb
      exact CBOR.eqNested_atom_none ha hb

/-- The number of a simple value (RFC 8949 §3.3). -/
def CBOR.simpleNum? : CBOR → Option Nat
  | .bool false => some 20
  | .bool true => some 21
  | .null => some 22
  | .undefined => some 23
  | .simple n => some n
  | _ => none

/-- A key that appears more than once in a map, as data items compare (RFC 8949
§5.6): numbers of different kinds are different keys, floats compare by value.
Equality needs fuel beyond the keys' depth. -/
def CBOR.dupKey? (kvs : List (CBOR × CBOR)) : Option CBOR :=
  go (CBOR.depthPairs kvs + 1) kvs
where
  go (fuel : Nat) : List (CBOR × CBOR) → Option CBOR
    | [] => none
    | (k, _) :: rest => if rest.any (fun (k', _) => CBOR.eqNested fuel k k') then some k else go fuel rest

/-! ### Finding a repeated key quickly (ADR 0003) -/

/-- One step of `dupKeyFast`, from the last entry back: the atomic keys after
this entry, as a set, the other keys after it, and the result so far. -/
def CBOR.dupKeyStep (fuel : Nat) (kv : CBOR × CBOR)
    (st : Std.HashSet CBOR.AtomKey × List CBOR × Option CBOR) :
    Std.HashSet CBOR.AtomKey × List CBOR × Option CBOR :=
  let (seen, others, r) := st
  match CBOR.atomKey? kv.1 with
  -- Look up before inserting, so that the set is not shared and is updated in place.
  | some a => if seen.contains a then (seen.insert a, others, some kv.1) else (seen.insert a, others, r)
  | none => (seen, kv.1 :: others, if others.any (CBOR.eqNested fuel kv.1) then some kv.1 else r)

/-- `dupKey?` in linear time for atomic keys, which are looked up in a hash
set. Floats, arrays, maps and tags are compared with each other pairwise, as
before; they are never equal to an atomic key. -/
def CBOR.dupKeyFast (kvs : List (CBOR × CBOR)) : Option CBOR :=
  (kvs.foldr (CBOR.dupKeyStep (CBOR.depthPairs kvs + 1)) (∅, [], none)).2.2

theorem CBOR.dupKeyFast_foldr (fuel : Nat) (kvs : List (CBOR × CBOR)) :
    let st := kvs.foldr (CBOR.dupKeyStep (fuel + 1)) (∅, [], none)
    (∀ a, st.1.contains a = true ↔ ∃ p ∈ kvs, p.1.atomKey? = some a) ∧
      st.2.1 = (kvs.filter (·.1.atomKey?.isNone)).map (·.1) ∧
      st.2.2 = CBOR.dupKey?.go (fuel + 1) kvs := by
  induction kvs with
  | nil => simp [CBOR.dupKey?.go]
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons]
    generalize kvs.foldr (CBOR.dupKeyStep (fuel + 1)) (∅, [], none) = st at h1 h2 h3
    obtain ⟨seen, others, r⟩ := st
    simp only at h1 h2 h3
    cases hk : k.atomKey? with
    | some x =>
      have hany : (kvs.any fun p => CBOR.eqNested (fuel + 1) k p.1) = seen.contains x := by
        apply Bool.eq_iff_iff.mpr
        rw [h1, List.any_eq_true]
        constructor
        · rintro ⟨p, hp, he⟩
          cases hp' : p.1.atomKey? with
          | none => simp [(CBOR.eqNested_atom_none hk hp').1] at he
          | some y =>
            rw [CBOR.eqNested_atom hk hp'] at he
            simp only [decide_eq_true_eq] at he
            exact ⟨p, hp, he ▸ hp'⟩
        · rintro ⟨p, hp, hp'⟩
          exact ⟨p, hp, by rw [CBOR.eqNested_atom hk hp']; simp⟩
      have hstep : CBOR.dupKeyStep (fuel + 1) (k, v) (seen, others, r) =
          (seen.insert x, others, if seen.contains x then some k else r) := by
        simp only [CBOR.dupKeyStep, hk]
        split <;> simp_all
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · intro a
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
          h1, List.mem_cons, exists_eq_or_imp, hk, Option.some.injEq]
      · simp [h2, hk]
      · simp only [CBOR.dupKey?.go, h3, ← hany]
    | none =>
      have hany : (kvs.any fun p => CBOR.eqNested (fuel + 1) k p.1) =
          others.any (CBOR.eqNested (fuel + 1) k) := by
        rw [h2, List.any_map, List.any_filter]
        congr 1
        funext p
        cases hp : p.1.atomKey? with
        | none => simp
        | some y => simp [(CBOR.eqNested_atom_none hp hk).2]
      refine ⟨?_, ?_, ?_⟩
      · intro a
        simp [CBOR.dupKeyStep, hk, h1]
      · simp [CBOR.dupKeyStep, hk, h2]
      · simp only [CBOR.dupKeyStep, hk, CBOR.dupKey?.go, h3, ← hany]

@[csimp] theorem CBOR.dupKey?_eq_fast : @CBOR.dupKey? = @CBOR.dupKeyFast := by
  funext kvs
  exact ((CBOR.dupKeyFast_foldr _ kvs).2.2).symm

/-- Whether the keys of a map are distinct (RFC 8949 §5.6). -/
def CBOR.keysDistinct (kvs : List (CBOR × CBOR)) : Bool := (CBOR.dupKey? kvs).isNone

mutual
/-- Whether every map in `v`, at any depth, keys included, has distinct keys:
whether `v` is valid CBOR (RFC 8949 §5.6), whatever schema it is checked
against (ADR 0011). -/
def CBOR.distinct : CBOR → Bool
  | .array xs => CBOR.distinctList xs
  | .map kvs => CBOR.keysDistinct kvs && CBOR.distinctPairs kvs
  | .tag _ v => CBOR.distinct v
  | _ => true

def CBOR.distinctList : List CBOR → Bool
  | [] => true
  | x :: xs => CBOR.distinct x && CBOR.distinctList xs

def CBOR.distinctPairs : List (CBOR × CBOR) → Bool
  | [] => true
  | (k, v) :: kvs => CBOR.distinct k && CBOR.distinct v && CBOR.distinctPairs kvs
end

/-- Whether `v` equals `c` as `.eq` compares them (RFC 8610 §3.8.6): two numbers
by value, whether integers or floats; anything else as `eqNested` does, with
fuel beyond the depth of `c`. -/
def CBOR.eqValue (c v : CBOR) : Bool :=
  match c.numValue?, v.numValue? with
  | some x, some y => x.compare y == some .eq
  | _, _ => CBOR.eqNested (c.depth + 1) c v

end Cwtch
