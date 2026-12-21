import Cwytch.CBOR.Encoded
import Cwytch.CBOR.Decode
import Cwytch.Semantics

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

`meets P e` says that every part of `e` keeps the rules of `P`. `check` finds
the first part that doesn't, in the order of the bytes, with its path and
offset; `check_ok_iff` proves that it finds one exactly when `meets` is
false.

The named profiles are `wellFormed` (no rules), `preferred` (RFC 8949 §4.1),
`deterministic` (§4.2.1) and `canonical7049` (RFC 7049 §3.9, which leaves
floats alone). The encoding `CBOR.preferred` chooses meets `preferred` except
for floats, whose width it keeps (ADR 0005): `meets_preferred`.
-/

namespace Cwytch.CBOR

/-- How map keys must be ordered, by their encodings. -/
inductive KeyOrder where
  | any
  /-- Bytewise lexicographic (RFC 8949 §4.2.1). -/
  | bytewise
  /-- Shorter first, then bytewise (RFC 7049 §3.9, RFC 8949 §4.2.3). -/
  | lengthFirst
  deriving Repr, DecidableEq, Inhabited

/-- Bytewise lexicographic order on encodings, a prefix first. -/
def lexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLe as bs)

namespace KeyOrder

/-- Whether the encoding `a` may come before `b`. -/
def le : KeyOrder → List UInt8 → List UInt8 → Bool
  | any, _, _ => true
  | bytewise, a, b => lexLe a b
  | lengthFirst, a, b => a.length < b.length || (a.length == b.length && lexLe a b)

/-- Whether a list of encodings is in this order. -/
def sorted (o : KeyOrder) : List (List UInt8) → Bool
  | a :: b :: rest => o.le a b && sorted o (b :: rest)
  | _ => true

/-- The first encoding (by index) that comes after one it should come before. -/
def firstUnsorted (o : KeyOrder) : List (List UInt8) → Option Nat
  | a :: b :: rest => if o.le a b then (firstUnsorted o (b :: rest)).map (· + 1) else some 1
  | _ => none

@[simp] theorem sorted_any : ∀ l : List (List UInt8), any.sorted l = true
  | [] | [_] => rfl
  | _ :: b :: rest => by simp [sorted, le, sorted_any (b :: rest)]

def name : KeyOrder → String
  | any => "any"
  | bytewise => "bytewise"
  | lengthFirst => "length-first"

end KeyOrder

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
  | none =>
    let rs := rules.filter fun (_, Q) => (union P Q).toOption == some P
    ", ".intercalate (rs.map (·.1))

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

end Profile

/-- Whether a float of width `w'` holds the float `w bits` exactly: its value,
or for a NaN its payload. -/
def _root_.Cwytch.FloatWidth.holds (w' w : FloatWidth) (bits : Nat) : Bool :=
  match w.value bits with
  | .nan =>
    let (_, f, _) := w.layout
    let (_, f', _) := w'.layout
    f' ≥ f || bits % 2 ^ (f - f') == 0
  | v => v.fits w'

/-- Whether `w` is the narrowest width that holds the float `w bits`. -/
def _root_.Cwytch.FloatWidth.narrowest (w : FloatWidth) (bits : Nat) : Bool :=
  match w with
  | .half => true
  | .single => !FloatWidth.half.holds w bits
  | .double => !FloatWidth.half.holds w bits && !FloatWidth.single.holds w bits

namespace Profile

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

namespace Check

/-- `path` is kept in reverse. -/
def fail {α : Type} (rule : Rule) (path : List PathStep) (offset : Nat) (detail : String) :
    Except Violation α :=
  .error { rule, path := path.reverse, offset, detail }

def bytesText (n : Nat) : String := if n = 1 then "1 byte" else s!"{n} bytes"

/-- The argument `n` of `what`, written with width `w`. -/
def arg (P : Profile) (path : List PathStep) (off : Nat) (what : String) (w : ArgWidth) (n : Nat) :
    Except Violation Unit :=
  if P.argOk w n then pure ()
  else fail .shortestArgs path off
    s!"{what} is written in {bytesText (w.bytes + 1)}, where {bytesText ((ArgWidth.shortest n).bytes + 1)} would do"

def len (P : Profile) (path : List PathStep) (off : Nat) (what : String) (n : Nat) : Length → Except Violation Unit
  | .definite w => arg P path off s!"the length of {what} ({n})" w n
  | .indefinite =>
    if !P.definite then pure () else fail .definite path off s!"{what} has an indefinite length"

/-- A string, with its chunks. -/
def str {α : Type} (P : Profile) (path : List PathStep) (off : Nat) (what : String) (size : α → Nat) :
    Str α → Except Violation Unit
  | .definite c => arg P path off s!"the length of {what} ({size c.val})" c.w (size c.val)
  | .indefinite cs =>
    if P.definite then fail .definite path off s!"{what} has an indefinite length"
    else go 0 (off + 1) cs
where
  go (i off : Nat) : List (Chunk α) → Except Violation Unit
    | [] => pure ()
    | c :: cs => do
      arg P path off s!"the length of chunk {i} of {what} ({size c.val})" c.w (size c.val)
      go (i + 1) (off + 1 + c.w.bytes + size c.val) cs

def float (P : Profile) (path : List PathStep) (off : Nat) (w : FloatWidth) (bits : Nat) :
    Except Violation Unit :=
  if P.floatOk w bits then pure ()
  else
    let narrower := if FloatWidth.half.holds w bits then FloatWidth.half else .single
    fail .shortestFloats path off
      s!"the float {toDiag (.float w bits)} is written as {w.name}, but {narrower.name} holds it exactly"

def keys (P : Profile) (path : List PathStep) (off : Nat) (kvs : List (Encoded × Encoded)) :
    Except Violation Unit := do
  let encs := kvs.map (·.1.serialize)
  if !P.keyOrder.sorted encs then
    let i := (P.keyOrder.firstUnsorted encs).getD 0
    let key (j : Nat) := (kvs[j]?.map (toDiag ·.1.forget)).getD "?"
    fail (.keyOrder P.keyOrder) path off
      s!"the key {key i} (entry {i}) comes after {key (i - 1)}, but sorts before it"
  else if P.distinctKeys && !CBOR.keysDistinct (Encoded.forgetPairs kvs) then
    let k := ((CBOR.dupKey? (Encoded.forgetPairs kvs)).map toDiag).getD "?"
    fail .distinctKeys path off s!"the key {k} appears more than once"
  else pure ()

end Check

mutual
/-- The first part of `e` (which starts at byte `off`, at `path`, kept in
reverse) that breaks a rule of `P`, or else the number of bytes `e` takes. -/
def check (P : Profile) (path : List PathStep) (off : Nat) : Encoded → Except Violation Nat
  | .uint w n => do Check.arg P path off s!"the integer {n}" w n; pure (1 + w.bytes)
  | .nint w n => do Check.arg P path off s!"the negative integer's argument {n}" w n; pure (1 + w.bytes)
  | .bytes s => do
    Check.str P path off "a byte string" List.length s
    pure (s.serialize 2 id).length
  | .text s => do
    Check.str P path off "a text string" utf8Size s
    pure (s.serialize 3 utf8).length
  | .array len xs => do
    Check.len P path off "an array" xs.length len
    let h := (len.head 4 xs.length).length
    let n ← checkList P path 0 (off + h) xs
    pure (h + n + len.trailer.length)
  | .map len kvs => do
    Check.len P path off "a map" kvs.length len
    Check.keys P path off kvs
    let h := (len.head 5 kvs.length).length
    let n ← checkPairs P path 0 (off + h) kvs
    pure (h + n + len.trailer.length)
  | .tag w t v => do
    Check.arg P path off s!"the tag number {t}" w t
    let n ← check P (.tagged t :: path) (off + 1 + w.bytes) v
    pure (1 + w.bytes + n)
  | .float w bits => do Check.float P path off w bits; pure (1 + w.bytes)
  | .simple n => pure (if n < 24 then 1 else 2)
  | .bool _ | .null | .undefined => pure 1

def checkList (P : Profile) (path : List PathStep) (i off : Nat) : List Encoded → Except Violation Nat
  | [] => pure 0
  | x :: xs => do
    let n ← check P (.item i :: path) off x
    let m ← checkList P path (i + 1) (off + n) xs
    pure (n + m)

def checkPairs (P : Profile) (path : List PathStep) (i off : Nat) :
    List (Encoded × Encoded) → Except Violation Nat
  | [] => pure 0
  | (k, v) :: kvs => do
    let n ← check P (.key i k.forget :: path) off k
    let m ← check P (.value i k.forget :: path) (off + n) v
    let r ← checkPairs P path (i + 1) (off + n + m) kvs
    pure (n + m + r)
end

/-- The violation a check of one part found, if any. -/
def Check.found : Except Violation Unit → List Violation
  | .error v => [v]
  | .ok _ => []

mutual
/-- Every part of `e` (which starts at byte `off`, at `path`, kept in reverse)
that breaks a rule of `P`, in the order they are written, and the number of
bytes `e` takes: as `check`, but going on past a violation. -/
def collect (P : Profile) (path : List PathStep) (off : Nat) : Encoded → List Violation × Nat
  | .uint w n => (Check.found (Check.arg P path off s!"the integer {n}" w n), 1 + w.bytes)
  | .nint w n =>
    (Check.found (Check.arg P path off s!"the negative integer's argument {n}" w n), 1 + w.bytes)
  | .bytes s => (Check.found (Check.str P path off "a byte string" List.length s), (s.serialize 2 id).length)
  | .text s => (Check.found (Check.str P path off "a text string" utf8Size s), (s.serialize 3 utf8).length)
  | .array len xs =>
    let h := (len.head 4 xs.length).length
    let (vs, n) := collectList P path 0 (off + h) xs
    (Check.found (Check.len P path off "an array" xs.length len) ++ vs, h + n + len.trailer.length)
  | .map len kvs =>
    let h := (len.head 5 kvs.length).length
    let (vs, n) := collectPairs P path 0 (off + h) kvs
    (Check.found (Check.len P path off "a map" kvs.length len) ++ Check.found (Check.keys P path off kvs) ++ vs,
      h + n + len.trailer.length)
  | .tag w t v =>
    let (vs, n) := collect P (.tagged t :: path) (off + 1 + w.bytes) v
    (Check.found (Check.arg P path off s!"the tag number {t}" w t) ++ vs, 1 + w.bytes + n)
  | .float w bits => (Check.found (Check.float P path off w bits), 1 + w.bytes)
  | .simple n => ([], if n < 24 then 1 else 2)
  | .bool _ | .null | .undefined => ([], 1)

def collectList (P : Profile) (path : List PathStep) (i off : Nat) : List Encoded → List Violation × Nat
  | [] => ([], 0)
  | x :: xs =>
    let (vs, n) := collect P (.item i :: path) off x
    let (ws, m) := collectList P path (i + 1) (off + n) xs
    (vs ++ ws, n + m)

def collectPairs (P : Profile) (path : List PathStep) (i off : Nat) :
    List (Encoded × Encoded) → List Violation × Nat
  | [] => ([], 0)
  | (k, v) :: kvs =>
    let (vs, n) := collect P (.key i k.forget :: path) off k
    let (ws, m) := collect P (.value i k.forget :: path) (off + n) v
    let (us, r) := collectPairs P path (i + 1) (off + n + m) kvs
    (vs ++ ws ++ us, n + m + r)
end

/-- Every part of `e` that breaks a rule of `P`, in the order they are
written; the first is `firstViolation`'s. -/
def Profile.violations (P : Profile) (e : Encoded) : List Violation := (collect P [] 0 e).1

/-- The part of `e` at `path` (root first). -/
def Encoded.at? : Encoded → List PathStep → Option Encoded
  | e, [] => some e
  | .array _ xs, .item i :: p => xs[i]? >>= (Encoded.at? · p)
  | .map _ kvs, .key i _ :: p => kvs[i]? >>= fun (k, _) => Encoded.at? k p
  | .map _ kvs, .value i _ :: p => kvs[i]? >>= fun (_, v) => Encoded.at? v p
  | .tag _ _ v, .tagged _ :: p => Encoded.at? v p
  | _, _ => none

/-- The first part of `e` that breaks a rule of `P`, if any. -/
def Profile.firstViolation (P : Profile) (e : Encoded) : Option Violation :=
  match check P [] 0 e with
  | .error v => some v
  | .ok _ => none

/-! ## `check` finds a violation exactly when `meets` is false -/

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

theorem okB_fail {α : Type} (r : Rule) (p : List PathStep) (o : Nat) (d : String) :
    okB (fail r p o d : Except Violation α) = false := rfl

@[simp] theorem okB_arg (P : Profile) (p : List PathStep) (o : Nat) (s : String) (w : ArgWidth) (n : Nat) :
    okB (arg P p o s w n) = P.argOk w n := by
  unfold arg; split <;> simp_all [okB_fail]

@[simp] theorem okB_len (P : Profile) (p : List PathStep) (o : Nat) (s : String) (n : Nat) (l : Length) :
    okB (len P p o s n l) = P.lenOk n l := by
  cases l <;> simp [Check.len, Profile.lenOk]
  split <;> simp_all [okB_fail]

theorem okB_str_go {α : Type} (P : Profile) (p : List PathStep) (s : String) (size : α → Nat) :
    ∀ (i o : Nat) (cs : List (Chunk α)),
      okB (str.go P p s size i o cs) = cs.all fun c => P.argOk c.w (size c.val)
  | _, _, [] => rfl
  | i, o, c :: cs => by
    simp only [str.go, List.all_cons]
    rw [okB_bind _ _ _ (fun _ => okB_str_go P p s size _ _ cs), okB_arg]

@[simp] theorem okB_str {α : Type} (P : Profile) (p : List PathStep) (o : Nat) (s : String)
    (size : α → Nat) (x : Str α) : okB (str P p o s size x) = P.strOk size x := by
  cases x with
  | definite c => simp [str, Profile.strOk]
  | indefinite cs =>
    simp only [str, Profile.strOk]
    split <;> simp_all [okB_fail, okB_str_go]

@[simp] theorem okB_float (P : Profile) (p : List PathStep) (o : Nat) (w : FloatWidth) (bits : Nat) :
    okB (float P p o w bits) = P.floatOk w bits := by
  unfold float; split <;> simp_all [okB_fail]

@[simp] theorem okB_keys (P : Profile) (p : List PathStep) (o : Nat) (kvs : List (Encoded × Encoded)) :
    okB (keys P p o kvs) = P.keysOk kvs := by
  unfold keys Profile.keysOk
  simp only
  split
  · simp_all [okB_fail]
  split
  · simp_all [okB_fail]
  · by_cases hd : P.distinctKeys <;> simp_all

end Check

mutual
theorem okB_check (P : Profile) : ∀ (e : Encoded) (path : List PathStep) (off : Nat),
    okB (check P path off e) = meets P e
  | .uint w n, _, _ | .nint w n, _, _ => by
    simp only [check, meets]; rw [okB_bind _ _ true (fun _ => rfl)]; simp
  | .bytes s, _, _ | .text s, _, _ => by
    simp only [check, meets]; rw [okB_bind _ _ true (fun _ => rfl)]; simp
  | .float w bits, _, _ => by
    simp only [check, meets]; rw [okB_bind _ _ true (fun _ => rfl)]; simp
  | .simple _, _, _ | .bool _, _, _ | .null, _, _ | .undefined, _, _ => rfl
  | .array len xs, path, off => by
    simp only [check, meets]
    rw [okB_bind _ _ (meetsList P xs) (fun _ => by
      rw [okB_bind _ _ true (fun _ => rfl), okB_checkList]; simp)]
    simp
  | .map len kvs, path, off => by
    simp only [check, meets]
    rw [okB_bind _ _ (P.keysOk kvs && meetsPairs P kvs) (fun _ => by
      rw [okB_bind _ _ (meetsPairs P kvs) (fun _ => by
        rw [okB_bind _ _ true (fun _ => rfl), okB_checkPairs]; simp)]
      simp)]
    simp [Bool.and_assoc]
  | .tag w t v, path, off => by
    simp only [check, meets]
    rw [okB_bind _ _ (meets P v) (fun _ => by
      rw [okB_bind _ _ true (fun _ => rfl), okB_check P v]; simp)]
    simp

theorem okB_checkList (P : Profile) : ∀ (xs : List Encoded) (path : List PathStep) (i off : Nat),
    okB (checkList P path i off xs) = meetsList P xs
  | [], _, _, _ => rfl
  | x :: xs, path, i, off => by
    simp only [checkList, meetsList]
    have hx := okB_check P x (.item i :: path) off
    cases hc : check P (.item i :: path) off x with
    | error => simp_all [bind, Except.bind, okB]
    | ok n =>
      simp only [hc, okB] at hx
      simp only [bind, Except.bind, ← hx, Bool.true_and]
      rw [← okB_checkList P xs path (i + 1) (off + n)]
      cases checkList P path (i + 1) (off + n) xs <;> rfl

theorem okB_checkPairs (P : Profile) :
    ∀ (kvs : List (Encoded × Encoded)) (path : List PathStep) (i off : Nat),
      okB (checkPairs P path i off kvs) = meetsPairs P kvs
  | [], _, _, _ => rfl
  | (k, v) :: kvs, path, i, off => by
    simp only [checkPairs, meetsPairs]
    have hk := okB_check P k (.key i k.forget :: path) off
    cases hc : check P (.key i k.forget :: path) off k with
    | error => simp_all [bind, Except.bind, okB]
    | ok n =>
      simp only [hc, okB] at hk
      have hv := okB_check P v (.value i k.forget :: path) (off + n)
      cases hc' : check P (.value i k.forget :: path) (off + n) v with
      | error => simp_all [bind, Except.bind, okB]
      | ok m =>
        simp only [hc', okB] at hv
        simp only [bind, Except.bind, hc', ← hk, ← hv, Bool.true_and]
        rw [← okB_checkPairs P kvs path (i + 1) (off + n + m)]
        cases checkPairs P path (i + 1) (off + n + m) kvs <;> rfl
end

/-- `firstViolation` finds nothing exactly when every part keeps the rules. -/
theorem firstViolation_eq_none (P : Profile) (e : Encoded) :
    P.firstViolation e = none ↔ meets P e = true := by
  rw [← okB_check P e [] 0]
  unfold Profile.firstViolation
  cases check P [] 0 e <;> simp [okB]

/-! ## The encoding `preferred` chooses -/

mutual
/-- `CBOR.preferred` writes definite lengths and shortest arguments. It keeps
the width of floats, so it meets `Profile.preferred` only where those are
already the narrowest. -/
theorem meets_preferred : ∀ v : CBOR,
    meets { definite := true, shortestArgs := true } (preferred v) = true
  | .uint _ | .nint _ | .bytes _ | .text _ | .float _ _ | .bool _ | .null | .undefined | .simple _ => by
    simp [preferred, meets, Profile.argOk, Profile.strOk, Str.preferred, Profile.floatOk, utf8Size,
      length_utf8]
  | .array xs => by
    simp [preferred, meets, Profile.lenOk, Profile.argOk, length_preferredList,
      meetsList_preferredList xs]
  | .map kvs => by
    simp [preferred, meets, Profile.lenOk, Profile.argOk, Profile.keysOk,
      length_preferredPairs, meetsPairs_preferredPairs kvs]
  | .tag t v => by simp [preferred, meets, Profile.argOk, meets_preferred v]

theorem meetsList_preferredList : ∀ xs : List CBOR,
    meetsList { definite := true, shortestArgs := true } (preferredList xs) = true
  | [] => rfl
  | x :: xs => by simp [preferredList, meetsList, meets_preferred x, meetsList_preferredList xs]

theorem meetsPairs_preferredPairs : ∀ kvs : List (CBOR × CBOR),
    meetsPairs { definite := true, shortestArgs := true } (preferredPairs kvs) = true
  | [] => rfl
  | (k, v) :: kvs => by
    simp [preferredPairs, meetsPairs, meets_preferred k, meets_preferred v,
      meetsPairs_preferredPairs kvs]
end

/-! ## Offsets are where the parts start -/

theorem length_beBytes : ∀ k n : Nat, (beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [beBytes, length_beBytes k n]

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem pure_ok {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  simp only [pure, Except.pure, Except.ok.injEq] at h; exact h

open Encoded in
mutual
/-- What `check` counts for a part is the number of bytes it takes, so each
offset `check` reports is where that part starts. -/
theorem check_size (P : Profile) : ∀ (e : Encoded) (path : List PathStep) (off n : Nat),
    check P path off e = .ok n → n = e.serialize.length
  | .uint w n, _, _, _, h | .nint w n, _, _, _, h | .float w n, _, _, _, h => by
    simp only [check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    rw [← pure_ok h]
    try simp [serialize, argHead, length_beBytes, Nat.add_comm]
    try (cases w <;> simp [serialize, length_beBytes, FloatWidth.bytes])
  | .bytes s, _, _, _, h | .text s, _, _, _, h => by
    simp only [check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    rw [← pure_ok h]; rfl
  | .simple k, _, _, _, h => by
    simp only [check] at h
    rw [← pure_ok h]; simp only [serialize]; split <;> rfl
  | .bool b, _, _, _, h => by cases b <;> (simp only [check] at h; rw [← pure_ok h]; rfl)
  | .null, _, _, _, h | .undefined, _, _, _, h => by
    simp only [check] at h; rw [← pure_ok h]; rfl
  | .array len xs, path, off, _, h => by
    simp only [check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨m, hm, h⟩ := bind_ok h
    rw [← pure_ok h, checkList_size P xs _ _ _ _ hm]
    simp [serialize, Nat.add_assoc]
  | .map len kvs, path, off, _, h => by
    simp only [check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨m, hm, h⟩ := bind_ok h
    rw [← pure_ok h, checkPairs_size P kvs _ _ _ _ hm]
    simp [serialize, Nat.add_assoc]
  | .tag w t v, path, off, _, h => by
    simp only [check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨m, hm, h⟩ := bind_ok h
    rw [← pure_ok h, check_size P v _ _ _ hm]
    simp [serialize, argHead, length_beBytes]; omega

theorem checkList_size (P : Profile) : ∀ (xs : List Encoded) (path : List PathStep) (i off n : Nat),
    checkList P path i off xs = .ok n → n = (serializeList xs).length
  | [], _, _, _, _, h => by simp only [checkList] at h; rw [← pure_ok h]; rfl
  | x :: xs, path, i, off, _, h => by
    simp only [checkList] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    rw [← pure_ok h, check_size P x _ _ _ ha, checkList_size P xs _ _ _ _ hb]
    simp [serializeList]

theorem checkPairs_size (P : Profile) :
    ∀ (kvs : List (Encoded × Encoded)) (path : List PathStep) (i off n : Nat),
      checkPairs P path i off kvs = .ok n → n = (serializePairs kvs).length
  | [], _, _, _, _, h => by simp only [checkPairs] at h; rw [← pure_ok h]; rfl
  | (k, v) :: kvs, path, i, off, _, h => by
    simp only [checkPairs] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨c, hc, h⟩ := bind_ok h
    rw [← pure_ok h, check_size P k _ _ _ ha, check_size P v _ _ _ hb,
      checkPairs_size P kvs _ _ _ _ hc]
    simp [serializePairs, Nat.add_assoc]
end

end Cwytch.CBOR
