import Cwytch.Semantics

/-!
# An executable validator

Groups are matched by a "list of successes": `arrG` returns every way the
group can match a prefix of the array (as the leftovers), so choices and
optional entries backtrack without any extra machinery.

Rules can be recursive, so the checker takes a fuel argument. Running out of
fuel only ever makes it reject, which keeps it sound for any fuel.

In a map, an entry that may repeat (`*`, `+`, `n*m`) takes the *first*
matching map entry each time, rather than trying every one, which would be
exponential. This keeps the validator sound but loses completeness when two
group entries can match the same keys; listing the wildcard entry last, as
the RFC recommends, avoids the problem.
-/

namespace Cwytch

/-- Up to `n` items of `xs` satisfying `f`, from the front: every count and
what is left after it. -/
def arrReps (f : CBOR → Bool) : Nat → List CBOR → List (Nat × List CBOR)
  | 0, xs => [(0, xs)]
  | n + 1, xs =>
    (0, xs) :: match xs with
      | x :: xs' => if f x then (arrReps f n xs').map fun (k, r) => (k + 1, r) else []
      | [] => []

/-- Every way to take out one entry satisfying `f`. -/
def pickAll {α : Type} (f : α → Bool) : List α → List (α × List α)
  | [] => []
  | x :: xs =>
    let rest := (pickAll f xs).map fun (y, ys) => (y, x :: ys)
    if f x then (x, xs) :: rest else rest

/-- Take out the first entry satisfying `f`, if there is one. -/
def pickFirst {α : Type} (f : α → Bool) : List α → List (α × List α)
  | [] => []
  | x :: xs =>
    if f x then [(x, xs)] else (pickFirst f xs).map fun (y, ys) => (y, x :: ys)

/-- Up to `n` entries satisfying `f`, taken out of `kvs`. With `first`, each
step uses `pickFirst`, otherwise `pickAll`. -/
def mapReps {α : Type} (f : α → Bool) (first : Bool) : Nat → List α → List (Nat × List α)
  | 0, kvs => [(0, kvs)]
  | n + 1, kvs =>
    (0, kvs) :: ((if first then pickFirst f kvs else pickAll f kvs).flatMap fun (_, kvs') =>
      (mapReps f first n kvs').map fun (k, r) => (k + 1, r))

/-! ## Faster versions, proved equal

The definitions above are the reference: proofs, and `decide +kernel`, use
them. Compiled code uses the versions below instead, through `@[csimp]`,
which Lean accepts only with a proof that the two are equal (ADR 0003). -/

/-- `arrReps` in one pass: the counts in reverse, after `acc`. -/
def arrRepsGo (f : CBOR → Bool) (k : Nat) : Nat → List CBOR → List (Nat × List CBOR) →
    List (Nat × List CBOR)
  | 0, xs, acc => (k, xs) :: acc
  | n + 1, xs, acc => match xs with
    | x :: xs' => if f x then arrRepsGo f (k + 1) n xs' ((k, xs) :: acc) else (k, xs) :: acc
    | [] => (k, xs) :: acc

/-- `arrReps`, in linear time. -/
def arrRepsFast (f : CBOR → Bool) (n : Nat) (xs : List CBOR) : List (Nat × List CBOR) :=
  (arrRepsGo f 0 n xs []).reverse

theorem arrRepsGo_eq (f : CBOR → Bool) : ∀ (n k : Nat) (xs : List CBOR) acc,
    arrRepsGo f k n xs acc = ((arrReps f n xs).map fun (j, r) => (k + j, r)).reverse ++ acc := by
  intro n
  induction n with
  | zero => intro k xs acc; simp [arrRepsGo, arrReps]
  | succ n ih =>
    intro k xs acc
    cases xs with
    | nil => simp [arrRepsGo, arrReps]
    | cons x xs =>
      by_cases h : f x <;>
        simp [arrRepsGo, arrReps, h, ih, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

@[csimp] theorem arrReps_eq_fast : @arrReps = @arrRepsFast := by
  funext f n xs
  simp [arrRepsFast, arrRepsGo_eq]

theorem pickFirst_length {α : Type} (f : α → Bool) : ∀ l : List α, (pickFirst f l).length ≤ 1
  | [] => by simp [pickFirst]
  | x :: xs => by
    by_cases h : f x <;> simp [pickFirst, h, pickFirst_length f xs]

/-- `mapReps` with `first`, in one pass: `pickFirst` gives at most one way
on at each step, so the counts form a chain. -/
def mapRepsGo {α : Type} (f : α → Bool) (k : Nat) : Nat → List α → List (Nat × List α) →
    List (Nat × List α)
  | 0, kvs, acc => (k, kvs) :: acc
  | n + 1, kvs, acc => match pickFirst f kvs with
    | [(_, kvs')] => mapRepsGo f (k + 1) n kvs' ((k, kvs) :: acc)
    | _ => (k, kvs) :: acc

/-- `mapReps` without `first`, as it is. It is a copy rather than a call to
`mapReps`, which compiled code would turn back into `mapRepsFast`. -/
def mapRepsAll {α : Type} (f : α → Bool) : Nat → List α → List (Nat × List α)
  | 0, kvs => [(0, kvs)]
  | n + 1, kvs =>
    (0, kvs) :: ((pickAll f kvs).flatMap fun (_, kvs') =>
      (mapRepsAll f n kvs').map fun (k, r) => (k + 1, r))

/-- `mapReps`, in linear time when `first` (the case of `*`, `+` and `n*m`). -/
def mapRepsFast {α : Type} (f : α → Bool) (first : Bool) (n : Nat) (kvs : List α) :
    List (Nat × List α) :=
  if first then (mapRepsGo f 0 n kvs []).reverse else mapRepsAll f n kvs

theorem mapRepsGo_eq {α : Type} (f : α → Bool) : ∀ (n k : Nat) (kvs : List α) acc,
    mapRepsGo f k n kvs acc =
      ((mapReps f true n kvs).map fun (j, r) => (k + j, r)).reverse ++ acc := by
  intro n
  induction n with
  | zero => intro k kvs acc; simp [mapRepsGo, mapReps]
  | succ n ih =>
    intro k kvs acc
    have hlen := pickFirst_length f kvs
    rcases h : pickFirst f kvs with _ | ⟨⟨y, kvs'⟩, _ | ⟨q, r⟩⟩
    · simp [mapRepsGo, mapReps, h]
    · simp [mapRepsGo, mapReps, h, ih, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    · simp [h] at hlen

theorem mapRepsAll_eq {α : Type} (f : α → Bool) : ∀ n (kvs : List α),
    mapRepsAll f n kvs = mapReps f false n kvs := by
  intro n
  induction n with
  | zero => intro kvs; simp [mapRepsAll, mapReps]
  | succ n ih => intro kvs; simp [mapRepsAll, mapReps, ih]

@[csimp] theorem mapReps_eq_fast : @mapReps = @mapRepsFast := by
  funext α f first n kvs
  cases first <;> simp [mapRepsFast, mapRepsGo_eq, mapRepsAll_eq]

def checkPrim (lo hi : Nat) : CBOR → Bool
  | .bytes b => lo ≤ b.length && b.length ≤ hi
  | .text s => lo ≤ s.utf8ByteSize && s.utf8ByteSize ≤ hi
  | .uint n => lo ≤ hi && byteLen n ≤ hi
  | _ => false

/-- The most repetitions worth trying for `o` against `len` items. -/
def Occ.bound (o : Occ) (len : Nat) : Nat := (o.hi.getD len).min len

mutual
def checkTy (S : Schema) : Nat → Ty → CBOR → Bool
  | 0, _, _ => false
  | fuel + 1, t, v =>
    match t, v with
    | .any, _ => true
    | .uint, .uint _ => true
    | .nint, .nint _ => true
    | .tstr, .text _ => true
    | .bstr, .bytes _ => true
    | .bool, .bool _ => true
    | .null, .null => true
    | .undefined, .undefined => true
    | .intLit i, v => v.toInt? == some i
    | .textLit s, .text s' => s == s'
    | .bytesLit b, .bytes b' => b == b'
    | .boolLit b, .bool b' => b == b'
    | .range lo hi, v => match v.toInt? with
      | some i => decide (lo ≤ i) && decide (i ≤ hi)
      | none => false
    | .size t lo hi, v => checkPrim lo hi v && checkTy S fuel t v
    | .cbor base inner seq, .bytes b =>
      checkTy S fuel base (.bytes b) && match CBOR.decodeContent seq b with
        | some w => checkTy S fuel inner w
        | none => false
    | .ref n args, v => match S.type? n args with
      | some t => checkTy S fuel t v
      | none => false
    | .alt a b, v => checkTy S fuel a v || checkTy S fuel b v
    | .array g, .array xs => (arrG S fuel g xs).any (·.isEmpty)
    | .map g, .map kvs => (mapG S fuel g kvs).any (·.isEmpty)
    | .tag n t, .tag m v => n == m && checkTy S fuel t v
    | _, _ => false

def arrG (S : Schema) : Nat → Group → List CBOR → List (List CBOR)
  | 0, _, _ => []
  | fuel + 1, g, xs =>
    match g with
    | .empty => [xs]
    | .entry o _ t | .kv o _ t _ =>
      (arrReps (fun x => checkTy S fuel t x) (o.bound xs.length) xs).filterMap
        fun (k, r) => if o.allows k then some r else none
    | .seq a b => (arrG S fuel a xs).flatMap fun ys => arrG S fuel b ys
    | .alt a b => arrG S fuel a xs ++ arrG S fuel b xs
    | .ref n args => match S.group? n args with
      | some g => arrG S fuel g xs
      | none => []

def mapG (S : Schema) : Nat → Group → List (CBOR × CBOR) → List (List (CBOR × CBOR))
  | 0, _, _ => []
  | fuel + 1, g, kvs =>
    let entries (o : Occ) (k v : Ty) :=
      (mapReps (fun p => checkTy S fuel k p.1 && checkTy S fuel v p.2)
          (o.hi != some 1) (o.bound kvs.length) kvs).filterMap
        fun (n, r) => if o.allows n then some r else none
    match g with
    | .empty => [kvs]
    | .entry o (some l) t => entries o (.textLit l) t
    | .entry _ none _ => []
    | .kv o k v _ => entries o k v
    | .seq a b => (mapG S fuel a kvs).flatMap fun r => mapG S fuel b r
    | .alt a b => mapG S fuel a kvs ++ mapG S fuel b kvs
    | .ref n args => match S.group? n args with
      | some g => mapG S fuel g kvs
      | none => []
end

/-- Fuel used by `validate`. -/
def defaultFuel : Nat := 256

def validate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Bool :=
  checkTy S fuel (.ref S.root []) v

end Cwytch
