import Cwtch.CBOR.Write

/-!
# Encoding variants

Other encodings of a data item (ADR 0010): one change, at one place, in an
`Encoded` tree. Most changes keep the data item (`Change.keeps`): a longer
argument, an indefinite length, a string split into chunks. Data that a
schema accepts in one of these encodings is accepted in all of them, since
validation sees only `forget` (`forget_modifyAt`), so they need no check
again.

Two changes keep the value in RFC 8949's data model but not Cwtch's data
item: a wider float (Cwtch keeps a float's width, ADR 0005, though matching
ignores it), and map entries in another order (map types pick members in the
map's order, ADR 0004, so this can change a verdict). These are checked
again.
-/

namespace Cwtch.CBOR

/-- One change to how an item is written. -/
inductive Change where
  /-- The item's argument (an integer, a tag number, a length, or the length
  of a string's first chunk) one width longer. -/
  | widen
  /-- An array's or map's length indefinite; a string as one chunk of an
  indefinite-length string. -/
  | indefinite
  /-- A string as two chunks, split after `n` bytes, or after `n`
  characters of a text string. -/
  | split (n : Nat)
  /-- A float in the next wider width. -/
  | widenFloat
  /-- Map entries `i` and `i + 1` swapped. -/
  | swap (i : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Change

/-- Whether the change keeps the data item. -/
def keeps : Change → Bool
  | widen | indefinite | split _ => true
  | widenFloat | swap _ => false

def name : Change → String
  | widen => "longer argument"
  | indefinite => "indefinite length"
  | split _ => "split into chunks"
  | widenFloat => "wider float"
  | swap _ => "entries swapped"

end Change

def ArgWidth.wider : ArgWidth → Option ArgWidth
  | .imm => some .w1
  | .w1 => some .w2
  | .w2 => some .w4
  | .w4 => some .w8
  | .w8 => none

def _root_.Cwtch.FloatWidth.wider : FloatWidth → Option FloatWidth
  | .half => some .single
  | .single => some .double
  | .double => none

/-- A string with its (first) chunk's length one width longer. -/
def Str.widen {α : Type} : Str α → Option (Str α)
  | .definite c => c.w.wider.map fun w => .definite { c with w }
  | .indefinite [] => none
  | .indefinite (c :: cs) => c.w.wider.map fun w => .indefinite ({ c with w } :: cs)

/-- A definite-length string as two chunks. -/
def Str.split {α : Type} (size : α → Nat) (cut : Nat → α → α × α) (n : Nat) : Str α → Option (Str α)
  | .definite c =>
    let (a, b) := cut n c.val
    some (.indefinite [⟨.shortest (size a), a⟩, ⟨.shortest (size b), b⟩])
  | .indefinite _ => none

def cutBytes (n : Nat) (b : List UInt8) : List UInt8 × List UInt8 := (b.take n, b.drop n)

def cutText (n : Nat) (s : String) : String × String :=
  (String.ofList (s.toList.take n), String.ofList (s.toList.drop n))

/-- The change at the item itself, if it applies there. -/
def Change.apply : Change → Encoded → Option Encoded
  | .widen, .uint w n => w.wider.map (.uint · n)
  | .widen, .nint w n => w.wider.map (.nint · n)
  | .widen, .tag w t v => w.wider.map (.tag · t v)
  | .widen, .array (.definite w) xs => w.wider.map fun w => .array (.definite w) xs
  | .widen, .map (.definite w) kvs => w.wider.map fun w => .map (.definite w) kvs
  | .widen, .bytes s => s.widen.map .bytes
  | .widen, .text s => s.widen.map .text
  | .indefinite, .array (.definite _) xs => some (.array .indefinite xs)
  | .indefinite, .map (.definite _) kvs => some (.map .indefinite kvs)
  | .indefinite, .bytes (.definite c) => some (.bytes (.indefinite [c]))
  | .indefinite, .text (.definite c) => some (.text (.indefinite [c]))
  | .split n, .bytes s => (s.split List.length cutBytes n).map .bytes
  | .split n, .text s => (s.split utf8Size cutText n).map .text
  | .widenFloat, .float w bits => w.wider.map fun w' => .float w' (w'.convert w bits)
  | .swap i, .map len kvs =>
    match kvs[i]?, kvs[i + 1]? with
    | some a, some b => some (.map len ((kvs.set i b).set (i + 1) a))
    | _, _ => none
  | _, _ => none

/-- `f` applied to the item at `path`. -/
def Encoded.modifyAt (f : Encoded → Option Encoded) : Encoded → List PathStep → Option Encoded
  | e, [] => f e
  | .array len xs, .item i :: p => do
    let x ← xs[i]?
    return .array len (xs.set i (← Encoded.modifyAt f x p))
  | .map len kvs, .key i _ :: p => do
    let (k, v) ← kvs[i]?
    return .map len (kvs.set i (← Encoded.modifyAt f k p, v))
  | .map len kvs, .value i _ :: p => do
    let (k, v) ← kvs[i]?
    return .map len (kvs.set i (k, ← Encoded.modifyAt f v p))
  | .tag w t v, .tagged _ :: p => (.tag w t ·) <$> Encoded.modifyAt f v p
  | _, _ => none

/-! ## Changes that keep the data item -/

namespace Encoded

theorem forgetList_eq_map : ∀ xs : List Encoded, forgetList xs = xs.map forget
  | [] => rfl
  | x :: xs => by simp [forgetList, forgetList_eq_map xs]

theorem forgetPairs_eq_map : ∀ kvs : List (Encoded × Encoded),
    forgetPairs kvs = kvs.map fun kv => (forget kv.1, forget kv.2)
  | [] => rfl
  | (k, v) :: kvs => by simp [forgetPairs, forgetPairs_eq_map kvs]

/-- Replacing an item by one that forgets to the same keeps the list's data
items. -/
theorem map_set_of_getElem? {α β : Type} (f : α → β) {l : List α} {i : Nat} {a b : α}
    (h : l[i]? = some a) (hab : f b = f a) : (l.set i b).map f = l.map f := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map, List.getElem_set]
  split <;> simp_all

end Encoded

open Encoded in
theorem Str.content_widen {α : Type} (join : List α → α) {s s' : Str α} (h : s.widen = some s') :
    s'.content join = s.content join := by
  cases s with
  | definite c => cases hw : c.w.wider <;> simp_all [Str.widen, Str.content] <;> subst h <;> rfl
  | indefinite cs =>
    cases cs with
    | nil => simp [Str.widen] at h
    | cons c cs => cases hw : c.w.wider <;> simp_all [Str.widen, Str.content] <;> subst h <;> rfl

theorem Str.content_split_bytes {n : Nat} {s s' : Str (List UInt8)}
    (h : s.split List.length cutBytes n = some s') : s'.content List.flatten = s.content List.flatten := by
  cases s <;> simp [Str.split] at h; subst h; simp [Str.content, cutBytes]

theorem Str.content_split_text {n : Nat} {s s' : Str String}
    (h : s.split utf8Size cutText n = some s') : s'.content String.join = s.content String.join := by
  cases s <;> simp [Str.split] at h; subst h
  simp [Str.content, cutText, String.join_cons, String.join_nil, ← String.ofList_append, String.ofList_toList]

theorem Change.forget_apply {c : Change} (hc : c.keeps = true) {e e' : Encoded}
    (h : c.apply e = some e') : e'.forget = e.forget := by
  unfold Change.apply at h
  split at h <;> simp [Change.keeps] at hc <;> simp at h
  all_goals first
    | (subst h; simp [Encoded.forget, Str.content, String.join_cons, String.join_nil]; done)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, hs, rfl⟩ := h; simp [Encoded.forget, Str.content_widen _ hs])
    | (obtain ⟨_, hs, rfl⟩ := h; simp [Encoded.forget, Str.content_split_bytes hs])
    | (obtain ⟨_, hs, rfl⟩ := h; simp [Encoded.forget, Str.content_split_text hs])

open Encoded in
/-- A change that keeps the item it is made at keeps the whole item. -/
theorem Encoded.forget_modifyAt {f : Encoded → Option Encoded}
    (hf : ∀ e e', f e = some e' → e'.forget = e.forget) :
    ∀ (p : List PathStep) (e e' : Encoded), e.modifyAt f p = some e' → e'.forget = e.forget
  | [], e, e', h => hf e e' (by simpa [modifyAt] using h)
  | .item i :: p, .array len xs, e', h => by
    simp only [modifyAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, x', hx', rfl⟩ := h
    simp [forget, forgetList_eq_map, map_set_of_getElem? forget hx (forget_modifyAt hf p x x' hx')]
  | .key i _ :: p, .map len kvs, e', h => by
    simp only [modifyAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨⟨k, v⟩, hkv, k', hk', rfl⟩ := h
    have := map_set_of_getElem? (fun kv : Encoded × Encoded => (forget kv.1, forget kv.2)) hkv
      (b := (k', v)) (by simp [forget_modifyAt hf p k k' hk'])
    simpa [forget, forgetPairs_eq_map] using this
  | .value i _ :: p, .map len kvs, e', h => by
    simp only [modifyAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨⟨k, v⟩, hkv, v', hv', rfl⟩ := h
    have := map_set_of_getElem? (fun kv : Encoded × Encoded => (forget kv.1, forget kv.2)) hkv
      (b := (k, v')) (by simp [forget_modifyAt hf p v v' hv'])
    simpa [forget, forgetPairs_eq_map] using this
  | .tagged _ :: p, .tag w t v, e', h => by
    simp only [modifyAt, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨v', hv', rfl⟩ := h
    simp [forget, forget_modifyAt hf p v v' hv']
  | .item _ :: _, .uint .., _, h | .item _ :: _, .nint .., _, h | .item _ :: _, .bytes _, _, h
  | .item _ :: _, .text _, _, h | .item _ :: _, .map .., _, h | .item _ :: _, .tag .., _, h
  | .item _ :: _, .float .., _, h | .item _ :: _, .bool _, _, h | .item _ :: _, .null, _, h
  | .item _ :: _, .undefined, _, h | .item _ :: _, .simple _, _, h => by simp [modifyAt] at h
  | .key .. :: _, .uint .., _, h | .key .. :: _, .nint .., _, h | .key .. :: _, .bytes _, _, h
  | .key .. :: _, .text _, _, h | .key .. :: _, .array .., _, h | .key .. :: _, .tag .., _, h
  | .key .. :: _, .float .., _, h | .key .. :: _, .bool _, _, h | .key .. :: _, .null, _, h
  | .key .. :: _, .undefined, _, h | .key .. :: _, .simple _, _, h => by simp [modifyAt] at h
  | .value .. :: _, .uint .., _, h | .value .. :: _, .nint .., _, h | .value .. :: _, .bytes _, _, h
  | .value .. :: _, .text _, _, h | .value .. :: _, .array .., _, h | .value .. :: _, .tag .., _, h
  | .value .. :: _, .float .., _, h | .value .. :: _, .bool _, _, h | .value .. :: _, .null, _, h
  | .value .. :: _, .undefined, _, h | .value .. :: _, .simple _, _, h => by simp [modifyAt] at h
  | .tagged _ :: _, .uint .., _, h | .tagged _ :: _, .nint .., _, h | .tagged _ :: _, .bytes _, _, h
  | .tagged _ :: _, .text _, _, h | .tagged _ :: _, .array .., _, h | .tagged _ :: _, .map .., _, h
  | .tagged _ :: _, .float .., _, h | .tagged _ :: _, .bool _, _, h | .tagged _ :: _, .null, _, h
  | .tagged _ :: _, .undefined, _, h | .tagged _ :: _, .simple _, _, h => by simp [modifyAt] at h

/-- A change that keeps the data item, made anywhere, keeps the data item. -/
theorem Change.forget_at {c : Change} (hc : c.keeps = true) {p : List PathStep} {e e' : Encoded}
    (h : e.modifyAt c.apply p = some e') : e'.forget = e.forget :=
  Encoded.forget_modifyAt (fun _ _ => Change.forget_apply hc) p e e' h

/-! ## All the variants of an encoding -/

/-- Every item in `e`, with its path: `e` first, then what it holds, in order. -/
partial def Encoded.places (e : Encoded) : List (List PathStep × Encoded) :=
  ([], e) :: match e with
    | .array _ xs => xs.zipIdx.flatMap fun (x, i) => under (.item i) x
    | .map _ kvs => kvs.zipIdx.flatMap fun ((k, v), i) =>
      under (.key i k.forget) k ++ under (.value i k.forget) v
    | .tag _ t v => under (.tagged t) v
    | _ => []
where
  under (s : PathStep) (x : Encoded) : List (List PathStep × Encoded) :=
    x.places.map fun (p, y) => (s :: p, y)

/-- Places to split a string of `n` bytes or characters: an empty first
chunk, after one, and in the middle. -/
def splits (n : Nat) : List Nat := ([0, 1, n / 2].filter (· < n)).eraseDups

/-- The changes to try at an item. -/
def Change.candidates : Encoded → List Change
  | .uint .. | .nint .. | .tag .. => [.widen]
  | .array .. => [.widen, .indefinite]
  | .map _ kvs => [.widen, .indefinite] ++ (List.range (kvs.length - 1)).map .swap
  | .bytes s => [.widen, .indefinite] ++ (splits (s.content List.flatten).length).map .split
  | .text s => [.widen, .indefinite] ++ (splits (s.content String.join).length).map .split
  | .float .. => [.widenFloat]
  | _ => []

/-- An encoding with one change. -/
structure Variant where
  path : List PathStep
  change : Change
  encoded : Encoded
  deriving Inhabited

/-- `c` at an item, if what it gives is well-formed. -/
def Change.applyWF (c : Change) (e : Encoded) : Option Encoded := (c.apply e).filter Encoded.wellFormed

theorem Change.forget_applyWF {c : Change} (hc : c.keeps = true) {e e' : Encoded}
    (h : c.applyWF e = some e') : e'.forget = e.forget := by
  simp only [Change.applyWF, Option.filter_eq_some_iff] at h
  exact Change.forget_apply hc h.1

/-- Every encoding of `e` with one change that is well-formed. Those whose
change `keeps` the data item forget to `e.forget` (`Change.forget_at`). When
`e` is well-formed, the change keeps the rest of it so, so only the item
changed is checked. -/
def Encoded.variants (e : Encoded) : List Variant :=
  let wf := e.wellFormed
  e.places.flatMap fun (p, x) => (Change.candidates x).filterMap fun c =>
    if wf then (e.modifyAt c.applyWF p).map (⟨p, c, ·⟩)
    else do
      let e' ← e.modifyAt c.apply p
      guard e'.wellFormed
      return ⟨p, c, e'⟩

theorem Variant.forget_of_mem {e : Encoded} {v : Variant} (h : v ∈ e.variants) (hc : v.change.keeps = true) :
    v.encoded.forget = e.forget := by
  simp only [Encoded.variants, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨p, _⟩, _, c, _, hv⟩ := h
  split at hv
  · simp only [Option.map_eq_some_iff] at hv
    obtain ⟨e', he', rfl⟩ := hv
    exact Encoded.forget_modifyAt (fun _ _ => Change.forget_applyWF hc) p e e' he'
  · simp only [bind, Option.bind_eq_some_iff, guard, pure] at hv
    obtain ⟨e', he', _, hv⟩ := hv
    split at hv <;> simp at hv
    subst hv
    exact Change.forget_at hc he'

end Cwtch.CBOR
