import Cwtch.CBOR.Encoded
import Cwtch.CBOR.Diag
import Cwtch.CBOR.Equal

/-!
# Encoding profiles

A profile is a set of rules about how data items may be written (ADR 0010):

* `definite`: no indefinite lengths;
* `shortestArgs`: every argument (integer, length, tag number) in its
  shortest form;
* `shortestFloats`: every float in the narrowest width that holds its value
  exactly (a NaN keeps its payload);
* `keyOrder`: map keys in order of their encodings, bytewise
  (RFC 8949 §4.2.1) or shorter first (RFC 7049 §3.9);
* `distinctKeys`: no key twice in a map, as data items compare (RFC 8949 §5.6).

`meets P e` says that every part of `e` keeps the rules of `P`. `collect`
finds every part that doesn't, in the order of the bytes, each with its path
and offset: `violations` (the first is `firstViolation`). It finds none
exactly when `meets` holds (`violations_eq_nil`), and the offsets are where
the parts start (`size_collect`).

The named profiles are `wellFormed` (no rules), `preferred` (RFC 8949 §4.1),
`deterministic` (§4.2.1) and `canonical7049` (RFC 7049 §3.9, which leaves
floats alone). The encoding `CBOR.preferred` chooses meets `preferred` except
for floats, whose width it keeps (ADR 0005): `meets_preferred`, in
`Cwtch.CBOR.Write`.
-/

namespace Cwtch.CBOR

structure Profile where
  definite : Bool := false
  shortestArgs : Bool := false
  shortestFloats : Bool := false
  keyOrder : KeyOrder := .any
  distinctKeys : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Profile

/-- Any well-formed encoding. -/
def wellFormed : Profile := {}

/-- Preferred serialization (RFC 8949 §4.1): definite lengths, shortest
arguments and floats. -/
def preferred : Profile := { definite := true, shortestArgs := true, shortestFloats := true }

/-- Core deterministic encoding (RFC 8949 §4.2.1): preferred serialization
with map keys sorted bytewise, and no key twice. -/
def deterministic : Profile := { preferred with keyOrder := .bytewise, distinctKeys := true }

/-- Canonical CBOR (RFC 7049 §3.9): definite lengths, shortest arguments, map
keys shorter first, and no key twice. It leaves the width of floats to the
application. -/
def canonical7049 : Profile :=
  { definite := true, shortestArgs := true, keyOrder := .lengthFirst, distinctKeys := true }

/-- The named profiles. -/
def named : List (String × Profile) :=
  [("well-formed", wellFormed), ("preferred", preferred), ("deterministic", deterministic),
    ("canonical-7049", canonical7049)]

/-- The rules a profile can be built from, by name, each as a profile with only
that rule. -/
def rules : List (String × Profile) :=
  [("definite-lengths", { definite := true }), ("shortest-arguments", { shortestArgs := true }),
    ("shortest-floats", { shortestFloats := true }), ("bytewise-keys", { keyOrder := .bytewise }),
    ("length-first-keys", { keyOrder := .lengthFirst }), ("distinct-keys", { distinctKeys := true })]

/-- Every rule of `P` and of `Q`. They can't ask for different key orders. -/
def union (P Q : Profile) : Except String Profile := do
  let keyOrder ← match P.keyOrder, Q.keyOrder with
    | .any, o | o, .any => pure o
    | o, o' => if o = o' then pure o else throw "a profile can't ask for two key orders"
  let P' : Profile := {
    definite := P.definite || Q.definite
    shortestArgs := P.shortestArgs || Q.shortestArgs
    shortestFloats := P.shortestFloats || Q.shortestFloats
    keyOrder := keyOrder
    distinctKeys := P.distinctKeys || Q.distinctKeys }
  pure P'

/-- The rules of `P`, each as a profile with only that rule. -/
def rulesOf (P : Profile) : List (String × Profile) :=
  rules.filter fun (_, Q) => (union P Q).toOption == some P

/-- A profile as the command line writes it: names of profiles and rules,
separated by commas, for all their rules (`deterministic`,
`well-formed,definite-lengths`). -/
def parse (s : String) : Except String Profile :=
  (s.splitOn ",").foldlM (init := wellFormed) fun P part =>
    let name := part.trimAscii.toString
    match (named ++ rules).lookup name with
    | some Q => union P Q
    | none =>
      let known := ", ".intercalate ((named ++ rules).map (·.1))
      throw s!"unknown profile or rule {name}: use one of {known}"

/-- The name of a profile: a named one's, or its rules. -/
def describe (P : Profile) : String :=
  match named.find? (·.2 == P) with
  | some (n, _) => n
  | none => ", ".intercalate (P.rulesOf.map (·.1))

/-! ## The rules for one part -/

/-- An argument `n` written with width `w`. -/
def argOk (P : Profile) (w : ArgWidth) (n : Nat) : Bool :=
  !P.shortestArgs || w == ArgWidth.shortest n

/-- The length `n` of an array or map. -/
def lenOk (P : Profile) (n : Nat) : Length → Bool
  | .definite w => P.argOk w n
  | .indefinite => !P.definite

/-- A string, whose content `a` takes `size a` bytes. -/
def strOk {α : Type} (P : Profile) (size : α → Nat) : Str α → Bool
  | .definite c => P.argOk c.w (size c.val)
  | .indefinite cs => !P.definite && cs.all fun c => P.argOk c.w (size c.val)

def floatOk (P : Profile) (w : FloatWidth) (bits : Nat) : Bool :=
  !P.shortestFloats || w.narrowest bits

/-- The order and distinctness of a map's keys. -/
def keysOk (P : Profile) (kvs : List (Encoded × Encoded)) : Bool :=
  P.keyOrder.sorted (kvs.map (·.1.serialize)) &&
    (!P.distinctKeys || CBOR.keysDistinct (Encoded.forgetPairs kvs))

end Profile

/-! ## Every part -/

/-- The length of a text string's content. -/
def utf8Size (s : String) : Nat := s.utf8ByteSize

mutual
/-- Whether every part of `e` keeps the rules of `P`. -/
def meets (P : Profile) : Encoded → Bool
  | .uint w n | .nint w n => P.argOk w n
  | .bytes s => P.strOk List.length s
  | .text s => P.strOk utf8Size s
  | .array len xs => P.lenOk xs.length len && meetsList P xs
  | .map len kvs => P.lenOk kvs.length len && P.keysOk kvs && meetsPairs P kvs
  | .tag w t v => P.argOk w t && meets P v
  | .float w bits => P.floatOk w bits
  | .bool _ | .null | .undefined | .simple _ => true

def meetsList (P : Profile) : List Encoded → Bool
  | [] => true
  | x :: xs => meets P x && meetsList P xs

def meetsPairs (P : Profile) : List (Encoded × Encoded) → Bool
  | [] => true
  | (k, v) :: kvs => meets P k && meets P v && meetsPairs P kvs
end

/-! ## Finding the first part that breaks a rule -/

/-- A step from an item to a part of it. -/
inductive PathStep where
  /-- An array's item. -/
  | item (i : Nat)
  /-- A map's key, at entry `i`. -/
  | key (i : Nat) (k : CBOR)
  /-- A map's value, at entry `i`, under key `k`. -/
  | value (i : Nat) (k : CBOR)
  /-- A tag's content. -/
  | tagged (n : Nat)
  deriving Repr, Inhabited

/-- A path as the explanations write it: `$`, `[i]` for an item, `[key]` for
a value, `#6.n` for a tag's content; a key itself is `<key k>`. -/
def PathStep.label : PathStep → String
  | .item i => s!"[{i}]"
  | .key _ k => s!"<key {toDiag k}>"
  | .value _ k => s!"[{toDiag k}]"
  | .tagged n => s!"#6.{n}"

def pathLabel (p : List PathStep) : String := p.foldl (fun s st => s ++ st.label) "$"

/-- The rules. -/
inductive Rule where
  | definite
  | shortestArgs
  | shortestFloats
  | keyOrder (o : KeyOrder)
  | distinctKeys
  deriving Repr, DecidableEq, Inhabited

def Rule.name : Rule → String
  | .definite => "definite lengths"
  | .shortestArgs => "shortest arguments"
  | .shortestFloats => "shortest floats"
  | .keyOrder o => s!"{o.name} key order"
  | .distinctKeys => "distinct keys"

/-- A part that breaks a rule: where it starts in the bytes, its path, and
what is wrong. -/
structure Violation where
  rule : Rule
  path : List PathStep
  offset : Nat
  detail : String
  deriving Repr, Inhabited

instance : ToString Violation :=
  ⟨fun v => s!"byte {v.offset}, at {pathLabel v.path}: {v.detail} ({v.rule.name})"⟩

/-- A step as `collect` keeps it while it looks: a map key as it is written,
made a data item only for the path of a violation. -/
inductive Loc where
  | item (i : Nat)
  | key (i : Nat) (k : Encoded)
  | value (i : Nat) (k : Encoded)
  | tagged (n : Nat)

def Loc.step : Loc → PathStep
  | .item i => .item i
  | .key i k => .key i k.forget
  | .value i k => .value i k.forget
  | .tagged n => .tagged n

/-- The bytes the head of an array or map takes. -/
def Length.headSize : Length → Nat
  | .definite w => 1 + w.bytes
  | .indefinite => 1

/-- The bytes a string takes, whose content `a` takes `size a` bytes. -/
def Str.byteSize {α : Type} (size : α → Nat) : Str α → Nat
  | .definite c => 1 + c.w.bytes + size c.val
  | .indefinite cs => cs.foldr (fun c n => 1 + c.w.bytes + size c.val + n) 2

namespace Check

/-- `path` is kept in reverse. -/
def fail {α : Type} (rule : Rule) (path : List Loc) (offset : Nat) (detail : String) :
    Except Violation α :=
  .error { rule, path := path.reverse.map Loc.step, offset, detail }

def bytesText (n : Nat) : String := if n = 1 then "1 byte" else s!"{n} bytes"

/-- The argument `n` of `what`, written with width `w`. What it is is worked
out only for a violation. -/
@[inline] def arg (P : Profile) (path : List Loc) (off : Nat) (what : Unit → String) (w : ArgWidth)
    (n : Nat) : Except Violation Unit :=
  if P.argOk w n then pure ()
  else fail .shortestArgs path off
    s!"{what ()} is written in {bytesText (w.bytes + 1)}, where {bytesText ((ArgWidth.shortest n).bytes + 1)} would do"

@[inline] def len (P : Profile) (path : List Loc) (off : Nat) (what : String) (n : Nat) :
    Length → Except Violation Unit
  | .definite w => arg P path off (fun _ => s!"the length of {what} ({n})") w n
  | .indefinite =>
    if !P.definite then pure () else fail .definite path off s!"{what} has an indefinite length"

/-- A string, with its chunks. -/
def str {α : Type} (P : Profile) (path : List Loc) (off : Nat) (what : String) (size : α → Nat) :
    Str α → Except Violation Unit
  | .definite c => arg P path off (fun _ => s!"the length of {what} ({size c.val})") c.w (size c.val)
  | .indefinite cs =>
    if P.definite then fail .definite path off s!"{what} has an indefinite length"
    else go 0 (off + 1) cs
where
  go (i off : Nat) : List (Chunk α) → Except Violation Unit
    | [] => pure ()
    | c :: cs => do
      arg P path off (fun _ => s!"the length of chunk {i} of {what} ({size c.val})") c.w (size c.val)
      go (i + 1) (off + 1 + c.w.bytes + size c.val) cs

def float (P : Profile) (path : List Loc) (off : Nat) (w : FloatWidth) (bits : Nat) :
    Except Violation Unit :=
  if P.floatOk w bits then pure ()
  else
    let narrower := if FloatWidth.half.holds w bits then FloatWidth.half else .single
    fail .shortestFloats path off
      s!"the float {toDiag (.float w bits)} is written as {w.name}, but {narrower.name} holds it exactly"

/-- The order of a map's keys, whose encodings are worked out only if the
profile asks for an order. -/
def order (P : Profile) (path : List Loc) (off : Nat) (kvs : List (Encoded × Encoded)) :
    Except Violation Unit :=
  if P.keyOrder == .any then pure ()
  else
    let encs := kvs.map (·.1.serialize)
    if P.keyOrder.sorted encs then pure ()
    else
      let i := (P.keyOrder.firstUnsorted encs).getD 0
      let key (j : Nat) := (kvs[j]?.map (toDiag ·.1.forget)).getD "?"
      fail (.keyOrder P.keyOrder) path off
        s!"the key {key i} (entry {i}) comes after {key (i - 1)}, but sorts before it"

def keys (P : Profile) (path : List Loc) (off : Nat) (kvs : List (Encoded × Encoded)) :
    Except Violation Unit := do
  order P path off kvs
  if P.distinctKeys && !CBOR.keysDistinct (Encoded.forgetPairs kvs) then
    let k := ((CBOR.dupKey? (Encoded.forgetPairs kvs)).map keyText).getD "?"
    fail .distinctKeys path off s!"the key {k} appears more than once"
  else pure ()

end Check

/-- The violation a check of one part found, if any. -/
def Check.found : Except Violation Unit → List Violation
  | .error v => [v]
  | .ok _ => []

mutual
/-- Every part of `e` (which starts at byte `off`, at `path`, kept in reverse)
that breaks a rule of `P`, in the order they are written, and the number of
bytes `e` takes. -/
def collect (P : Profile) (path : List Loc) (off : Nat) : Encoded → List Violation × Nat
  | .uint w n => (Check.found (Check.arg P path off (fun _ => s!"the integer {n}") w n), 1 + w.bytes)
  | .nint w n =>
    (Check.found (Check.arg P path off (fun _ => s!"the negative integer's argument {n}") w n),
      1 + w.bytes)
  | .bytes s => (Check.found (Check.str P path off "a byte string" List.length s), s.byteSize List.length)
  | .text s => (Check.found (Check.str P path off "a text string" utf8Size s), s.byteSize utf8Size)
  | .array len xs =>
    let h := len.headSize
    let r := collectList P path 0 (off + h) xs
    (Check.found (Check.len P path off "an array" xs.length len) ++ r.1, h + r.2 + len.trailer.length)
  | .map len kvs =>
    let h := len.headSize
    let r := collectPairs P path 0 (off + h) kvs
    (Check.found (Check.len P path off "a map" kvs.length len) ++ Check.found (Check.keys P path off kvs) ++ r.1,
      h + r.2 + len.trailer.length)
  | .tag w t v =>
    let r := collect P (.tagged t :: path) (off + 1 + w.bytes) v
    (Check.found (Check.arg P path off (fun _ => s!"the tag number {t}") w t) ++ r.1, 1 + w.bytes + r.2)
  | .float w bits => (Check.found (Check.float P path off w bits), 1 + w.bytes)
  | .simple n => ([], if n < 24 then 1 else 2)
  | .bool _ | .null | .undefined => ([], 1)

def collectList (P : Profile) (path : List Loc) (i off : Nat) : List Encoded → List Violation × Nat
  | [] => ([], 0)
  | x :: xs =>
    let r := collect P (.item i :: path) off x
    let s := collectList P path (i + 1) (off + r.2) xs
    (r.1 ++ s.1, r.2 + s.2)

def collectPairs (P : Profile) (path : List Loc) (i off : Nat) :
    List (Encoded × Encoded) → List Violation × Nat
  | [] => ([], 0)
  | (k, v) :: kvs =>
    let a := collect P (.key i k :: path) off k
    let b := collect P (.value i k :: path) (off + a.2) v
    let c := collectPairs P path (i + 1) (off + a.2 + b.2) kvs
    (a.1 ++ b.1 ++ c.1, a.2 + b.2 + c.2)
end

/-- Every part of `e` that breaks a rule of `P`, in the order they are
written. -/
def Profile.violations (P : Profile) (e : Encoded) : List Violation := (collect P [] 0 e).1

/-- The first part of `e` that breaks a rule of `P`, if any. -/
def Profile.firstViolation (P : Profile) (e : Encoded) : Option Violation := (P.violations e).head?

/-- The part of `e` at `path` (root first). -/
def Encoded.at? : Encoded → List PathStep → Option Encoded
  | e, [] => some e
  | .array _ xs, .item i :: p => xs[i]? >>= (Encoded.at? · p)
  | .map _ kvs, .key i _ :: p => kvs[i]? >>= fun (k, _) => Encoded.at? k p
  | .map _ kvs, .value i _ :: p => kvs[i]? >>= fun (_, v) => Encoded.at? v p
  | .tag _ _ v, .tagged _ :: p => Encoded.at? v p
  | _, _ => none

/-! ## `collect` finds a violation exactly when `meets` is false -/


/-- Whether a computation succeeded. -/
def okB {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

@[simp] theorem okB_pure {ε α : Type} (a : α) : okB (pure a : Except ε α) = true := rfl


theorem okB_bind {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (c : Bool)
    (hf : ∀ a, okB (f a) = c) : okB (x >>= f) = (okB x && c) := by
  cases x with
  | error => rfl
  | ok a => exact hf a

namespace Check

theorem okB_fail {α : Type} (r : Rule) (p : List Loc) (o : Nat) (d : String) :
    okB (fail r p o d : Except Violation α) = false := rfl

@[simp] theorem okB_arg (P : Profile) (p : List Loc) (o : Nat) (s : Unit → String) (w : ArgWidth) (n : Nat) :
    okB (arg P p o s w n) = P.argOk w n := by
  unfold arg; split <;> simp_all [okB_fail]

@[simp] theorem okB_len (P : Profile) (p : List Loc) (o : Nat) (s : String) (n : Nat) (l : Length) :
    okB (len P p o s n l) = P.lenOk n l := by
  cases l <;> simp [Check.len, Profile.lenOk]
  split <;> simp_all [okB_fail]

theorem okB_str_go {α : Type} (P : Profile) (p : List Loc) (s : String) (size : α → Nat) :
    ∀ (i o : Nat) (cs : List (Chunk α)),
      okB (str.go P p s size i o cs) = cs.all fun c => P.argOk c.w (size c.val)
  | _, _, [] => rfl
  | i, o, c :: cs => by
    simp only [str.go, List.all_cons]
    rw [okB_bind _ _ _ (fun _ => okB_str_go P p s size _ _ cs), okB_arg]

@[simp] theorem okB_str {α : Type} (P : Profile) (p : List Loc) (o : Nat) (s : String)
    (size : α → Nat) (x : Str α) : okB (str P p o s size x) = P.strOk size x := by
  cases x with
  | definite c => simp [str, Profile.strOk]
  | indefinite cs =>
    simp only [str, Profile.strOk]
    split <;> simp_all [okB_fail, okB_str_go]

@[simp] theorem okB_float (P : Profile) (p : List Loc) (o : Nat) (w : FloatWidth) (bits : Nat) :
    okB (float P p o w bits) = P.floatOk w bits := by
  unfold float; split <;> simp_all [okB_fail]

theorem okB_order (P : Profile) (p : List Loc) (o : Nat) (kvs : List (Encoded × Encoded)) :
    okB (order P p o kvs) = P.keyOrder.sorted (kvs.map (·.1.serialize)) := by
  unfold order
  split
  · next h => simp_all
  · simp only
    split <;> simp_all [okB_fail]

@[simp] theorem okB_keys (P : Profile) (p : List Loc) (o : Nat) (kvs : List (Encoded × Encoded)) :
    okB (keys P p o kvs) = P.keysOk kvs := by
  unfold keys Profile.keysOk
  rw [okB_bind _ _ (!P.distinctKeys || CBOR.keysDistinct (Encoded.forgetPairs kvs)), okB_order]
  intro _
  split
  · simp_all [okB_fail]
  · by_cases hd : P.distinctKeys <;> simp_all

end Check

private theorem isEmpty_append {α : Type} (a b : List α) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a <;> rfl

theorem Check.isEmpty_found (x : Except Violation Unit) : (found x).isEmpty = okB x := by
  cases x <;> rfl

mutual
theorem isEmpty_collect (P : Profile) : ∀ (e : Encoded) (path : List Loc) (off : Nat),
    (collect P path off e).1.isEmpty = meets P e
  | .uint _ _, _, _ | .nint _ _, _, _ | .bytes _, _, _ | .text _, _, _ | .float _ _, _, _
  | .simple _, _, _ | .bool _, _, _ | .null, _, _ | .undefined, _, _ => by
    simp [collect, meets, Check.isEmpty_found]
  | .array len xs, path, off => by
    simp [collect, meets, Check.isEmpty_found, isEmpty_append, isEmpty_collectList]
  | .map len kvs, path, off => by
    simp [collect, meets, Check.isEmpty_found, isEmpty_append, isEmpty_collectPairs, Bool.and_assoc]
  | .tag w t v, path, off => by
    simp [collect, meets, Check.isEmpty_found, isEmpty_append, isEmpty_collect P v]

theorem isEmpty_collectList (P : Profile) : ∀ (xs : List Encoded) (path : List Loc) (i off : Nat),
    (collectList P path i off xs).1.isEmpty = meetsList P xs
  | [], _, _, _ => rfl
  | x :: xs, path, i, off => by
    simp [collectList, meetsList, isEmpty_append, isEmpty_collect P x, isEmpty_collectList P xs]

theorem isEmpty_collectPairs (P : Profile) :
    ∀ (kvs : List (Encoded × Encoded)) (path : List Loc) (i off : Nat),
      (collectPairs P path i off kvs).1.isEmpty = meetsPairs P kvs
  | [], _, _, _ => rfl
  | (k, v) :: kvs, path, i, off => by
    simp [collectPairs, meetsPairs, isEmpty_append, isEmpty_collect P k, isEmpty_collect P v,
      isEmpty_collectPairs P kvs, Bool.and_assoc]
end

/-- `violations` finds nothing exactly when every part keeps the rules. -/
theorem violations_eq_nil (P : Profile) (e : Encoded) :
    P.violations e = [] ↔ meets P e = true := by
  rw [← isEmpty_collect P e [] 0, Profile.violations, List.isEmpty_iff]

/-- `firstViolation` finds nothing exactly when every part keeps the rules. -/
theorem firstViolation_eq_none (P : Profile) (e : Encoded) :
    P.firstViolation e = none ↔ meets P e = true := by
  rw [Profile.firstViolation, List.head?_eq_none_iff, violations_eq_nil]

/-! ## Offsets are where the parts start -/

theorem Length.length_head (mt n : Nat) (l : Length) : (l.head mt n).length = l.headSize := by
  cases l <;> simp [Length.head, Length.headSize, argHead, length_beBytes, Nat.add_comm]

theorem Str.length_serialize {α : Type} (mt : Nat) (content : α → List UInt8) (s : Str α) :
    (s.serialize mt content).length = s.byteSize fun a => (content a).length := by
  have hc (c : Chunk α) : (Str.serialize.chunk mt content c).length = 1 + c.w.bytes + (content c.val).length := by
    simp [Str.serialize.chunk, argHead, length_beBytes]; omega
  cases s with
  | definite c => exact hc c
  | indefinite cs =>
    simp only [Str.serialize, Str.byteSize, List.length_cons, List.length_append, List.length_flatMap]
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.foldr_cons, hc] at ih ⊢; omega

theorem length_utf8_eq_utf8Size (s : String) : (utf8 s).length = utf8Size s := by
  simp [utf8, utf8Size]

open Encoded in
mutual
/-- What `collect` counts for a part is the number of bytes it takes, so each
offset `collect` reports is where that part starts. -/
theorem size_collect (P : Profile) : ∀ (e : Encoded) (path : List Loc) (off : Nat),
    (collect P path off e).2 = e.serialize.length
  | .uint _ _, _, _ | .nint _ _, _, _ | .float _ _, _, _ => by
    simp [collect, serialize, argHead, length_beBytes, Nat.add_comm]
  | .bytes s, _, _ => by simp [collect, serialize, Str.length_serialize]
  | .text s, _, _ => by simp [collect, serialize, Str.length_serialize, length_utf8_eq_utf8Size]
  | .null, _, _ | .undefined, _, _ => rfl
  | .simple _, _, _ => by simp only [collect, serialize]; split <;> rfl
  | .bool b, _, _ => by cases b <;> rfl
  | .array len xs, path, off => by
    simp [collect, serialize, size_collectList, Length.length_head, Nat.add_assoc]
  | .map len kvs, path, off => by
    simp [collect, serialize, size_collectPairs, Length.length_head, Nat.add_assoc]
  | .tag w t v, path, off => by
    simp [collect, serialize, argHead, length_beBytes, size_collect P v]; omega

theorem size_collectList (P : Profile) : ∀ (xs : List Encoded) (path : List Loc) (i off : Nat),
    (collectList P path i off xs).2 = (serializeList xs).length
  | [], _, _, _ => rfl
  | x :: xs, path, i, off => by
    simp [collectList, serializeList, size_collect P x, size_collectList P xs]

theorem size_collectPairs (P : Profile) :
    ∀ (kvs : List (Encoded × Encoded)) (path : List Loc) (i off : Nat),
      (collectPairs P path i off kvs).2 = (serializePairs kvs).length
  | [], _, _, _ => rfl
  | (k, v) :: kvs, path, i, off => by
    simp [collectPairs, serializePairs, size_collect P k, size_collect P v,
      size_collectPairs P kvs, Nat.add_assoc]
end

end Cwtch.CBOR
