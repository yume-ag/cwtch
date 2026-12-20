import Cwytch.Generate
import Cwytch.Explain
import Cwytch.Completeness

/-!
# Near misses

Invalid data that is wrong in one place, in one way: a valid value with one
thing changed. A valid value's derivation (`deriveRoot`) says what each part of
it matched, so it says where a change should make the value fail, and how:
these are its *sites*. An item matched a range, so one just outside the range
should fail there; an array entry took as few items as it allows, so one fewer
should fail; a map entry picked a member it needs, so the map without it
should fail. Each site gives a few mutations.

A change can be absorbed: the item just outside the range matches another
choice, or the removed item is not missed. So each mutated value is checked
again, and kept only if the validator refuses it, failing where the change
was made (or inside it, or at a part enclosing it): it is then labelled with
the validator's own path and reason. A kept value comes with the validator's
outcome, `some false`, and so with a proof that it is not valid.
-/

namespace Cwytch.NearMiss

open Gen

/-! ## Paths into a value -/

/-- One step into a value. -/
inductive Step where
  /-- An item of an array. -/
  | item (i : Nat)
  /-- The value of the `i`th member of a map, whose key is `k`. -/
  | member (i : Nat) (k : CBOR)
  /-- What a tag, numbered `n`, holds. -/
  | tagged (n : Nat)
  /-- What a byte string holds, as `.cbor` reads it (as an array with `seq`). -/
  | embedded (seq : Bool)
  deriving Inhabited

abbrev Path := List Step

/-- A path as `Explain` labels the parts of a value: `$[1]["fee"]#6.24<cbor>`. -/
def Path.label (p : Path) : String :=
  p.foldl (init := "$") fun s step => match step with
    | .item i => s ++ s!"[{i}]"
    | .member _ k => s ++ keyLabel k
    | .tagged n => s ++ s!"#6.{n}"
    | .embedded _ => s ++ "<cbor>"

/-- What a byte string holds, if `.cbor` (or `.cborseq`, as an array) can read
it. -/
def embeddedValue (seq : Bool) (b : List UInt8) : Option CBOR := CBOR.decodeContent seq b

/-- A value as `.cbor` (or `.cborseq`, from an array) holds it. -/
def embed (seq : Bool) : CBOR → CBOR
  | .array xs => if seq then .bytes (xs.flatMap CBOR.encode) else .bytes (CBOR.encode (.array xs))
  | v => .bytes (CBOR.encode v)

/-- The part of `v` at `p`. -/
def valueAt? : CBOR → Path → Option CBOR
  | v, [] => some v
  | .array xs, .item i :: p => xs[i]? >>= (valueAt? · p)
  | .map kvs, .member i _ :: p => kvs[i]? >>= fun (_, w) => valueAt? w p
  | .tag _ w, .tagged _ :: p => valueAt? w p
  | .bytes b, .embedded seq :: p => embeddedValue seq b >>= (valueAt? · p)
  | _, _ => none

/-- `v` with the part at `p` changed by `f`, if `p` is in `v` and `f` applies. -/
def modifyAt (f : CBOR → Option CBOR) : CBOR → Path → Option CBOR
  | v, [] => f v
  | .array xs, .item i :: p => do
    let x ← xs[i]?
    return .array (xs.set i (← modifyAt f x p))
  | .map kvs, .member i _ :: p => do
    let (k, w) ← kvs[i]?
    return .map (kvs.set i (k, ← modifyAt f w p))
  | .tag n w, .tagged _ :: p => .tag n <$> modifyAt f w p
  | .bytes b, .embedded seq :: p => do
    embed seq <$> modifyAt f (← embeddedValue seq b) p
  | _, _ => none

/-! Edits on a container, for `modifyAt`. -/

/-- An array without `n` items from `start`. -/
def dropItems (start n : Nat) : CBOR → Option CBOR
  | .array xs => if start + n ≤ xs.length then some (.array (xs.take start ++ xs.drop (start + n))) else none
  | _ => none

/-- An array with `ys` put in before item `i`. -/
def insertItems (i : Nat) (ys : List CBOR) : CBOR → Option CBOR
  | .array xs => if i ≤ xs.length then some (.array (xs.take i ++ ys ++ xs.drop i)) else none
  | _ => none

/-- A map without its `i`th member. -/
def dropMember (i : Nat) : CBOR → Option CBOR
  | .map kvs => if i < kvs.length then some (.map (kvs.eraseIdx i)) else none
  | _ => none

/-- A map with the member `k => v` added at the end. Its key may equal another. -/
def addMember (k v : CBOR) : CBOR → Option CBOR
  | .map kvs => some (.map (kvs ++ [(k, v)]))
  | _ => none

/-- What a tag holds, without the tag. -/
def untag : CBOR → Option CBOR
  | .tag _ w => some w
  | _ => none

/-! ## Sites -/

/-- What a part of a valid value matched, which a change can make fail. -/
inductive Target where
  /-- The part matched `t` (it is the whole of what the part matched): a value
  of another kind should fail. -/
  | kind (t : Ty)
  /-- The part matched the primitive type or control `t`: a value just
  outside it should fail. -/
  | prim (t : Ty)
  /-- The part is a `.bits` value whose bits matched `ctl`. -/
  | bits (ctl : Ty)
  /-- The part is a byte string holding CBOR: bytes that aren't should fail. -/
  | cbor (seq : Bool)
  /-- The part is a tag whose number matched `num`. -/
  | tag (num : Ty)
  /-- In the array at the path, the entry `occ t` took `count` items, from
  `start`. -/
  | arrRun (occ : Occ) (t : Ty) (start count : Nat)
  /-- In the array at the path, the group `occ g` repeated once for each span
  (start, length) of items. -/
  | repRun (occ : Occ) (g : Group) (spans : List (Nat × Nat))
  /-- The array at the path, of `n` items, matched all of its group. -/
  | arrEnd (n : Nat)
  /-- In the map at the path, the entry `occ k => v` picked the members `picked`
  (indices). -/
  | mapEntry (occ : Occ) (k v : Ty) (cut : Bool) (picked : List Nat)
  /-- The map at the path matched all of its group. -/
  | mapEnd
  deriving Inhabited

/-- A site: a part of a valid value, the rule it is in, and what it matched. -/
structure Site where
  path : Path
  /-- The innermost rule the part is in, if any. -/
  rule : Option String
  target : Target
  deriving Inhabited

/-- How many items a match of an array group took. -/
def taken (xs : List CBOR) : Option (List CBOR) → Nat
  | some ys => xs.length - ys.length
  | none => 0

mutual
/-- The sites of a derivation of `v` (at `path`, in `rule`) that it matched:
only the parts of it that make it true are visited. `top` says whether this is
the whole of what `v` matched, rather than a part of a choice or control. -/
partial def _root_.Cwytch.Matches.sites {S : Schema} {t : Ty} {v : CBOR} {b : Bool} (path : Path)
    (rule : Option String) (top : Bool) (d : Matches S t v b) : List Site :=
  let site (target : Target) : Site := { path, rule, target }
  let here := if top then [site (.kind t)] else []
  here ++ match t, v, d with
  | .any, _, .prim _ => []
  | _, _, .prim _ => [site (.prim t)]
  | .cborOf _ seq, _, .cbor _ dw => site (.cbor seq) :: dw.sites (path ++ [.embedded seq]) rule true
  | .ref n _, _, .ref _ d' => d'.sites path (some n) false
  | _, _, .altL d' => d'.sites path rule false
  | _, _, .altR _ d2 => d2.sites path rule false
  | _, .array xs, .array da =>
    let (sites, _) := da.sites path rule 0
    sites ++ [site (.arrEnd xs.length)]
  | _, .map kvs, .map _ dm => dm.sites path rule kvs ++ [site .mapEnd]
  | .tagIn num _, .tag n _, .tagIn _ dw => site (.tag num) :: dw.sites (path ++ [.tagged n]) rule true
  | _, _, .and d1 d2 => d1.sites path rule false ++ d2.sites path rule false
  | .bitsOf ctl, _, .bits _ _ => [site (.bits ctl)]
  | _, _, _ => []

/-- The sites of the derivation of an array group, `offset` items in, and how
many items it took. -/
partial def _root_.Cwytch.ArrMatch.sites {S : Schema} {g : Group} {xs : List CBOR} {o : Option (List CBOR)}
    (path : Path) (rule : Option String) (offset : Nat) (d : ArrMatch S g xs o) : List Site × Nat :=
  match g, d with
  | .entry occ _ t, .entry dr | .kv occ _ t _, .kv dr => entrySites path rule occ t offset dr
  | _, .seq d1 d2 =>
    let (s1, n1) := d1.sites path rule offset
    let (s2, n2) := d2.sites path rule (offset + n1)
    (s1 ++ s2, n1 + n2)
  | _, .altL d' | _, .altR _ d' => d'.sites path rule offset
  | .ref n _, .ref _ d' => d'.sites path (some n) offset
  | .rep occ g', .rep dg =>
    let (sites, spans) := dg.sites path rule offset
    (sites ++ [{ path, rule, target := .repRun occ g' spans }], spans.foldl (· + ·.2) 0)
  | _, _ => ([], taken xs o)

/-- The sites of an entry `occ t` that took items from `offset`. -/
partial def entrySites {S : Schema} {t : Ty} {allow : Option Nat} {xs : List CBOR} {k : Nat}
    {rest : List CBOR} (path : Path) (rule : Option String) (occ : Occ) (t' : Ty) (offset : Nat)
    (dr : ArrReps S t allow xs k rest) : List Site × Nat :=
  let items := dr.items.1
  let sites := items.zipIdx offset |>.flatMap fun (⟨_, dx⟩, i) => dx.sites (path ++ [.item i]) rule true
  (sites ++ [{ path, rule, target := .arrRun occ t' offset items.length }], items.length)

/-- The sites of the repetitions of an array group, from `offset`, and the
span of items each took. -/
partial def _root_.Cwytch.ArrGReps.sites {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat} {xs : List CBOR}
    {r : Option (List CBOR)} (path : Path) (rule : Option String) (offset : Nat) :
    ArrGReps S g lo allow xs r → List Site × List (Nat × Nat)
  | .step _ dg _ dnext =>
    let (s1, n) := dg.sites path rule offset
    let (s2, spans) := dnext.sites path rule (offset + n)
    (s1 ++ s2, (offset, n) :: spans)
  | .empty _ dg _ => ((dg.sites path rule offset).1, [])
  | _ => ([], [])

/-- The sites of the derivation of a map group. -/
partial def _root_.Cwytch.MapMatch.sites {S : Schema} {g : Group} {kvs : List (CBOR × CBOR)} {r : MapOut}
    (path : Path) (rule : Option String) (all : List (CBOR × CBOR)) (d : MapMatch S g kvs r) : List Site :=
  match g, d with
  | .entry occ (some l) t, .entry dr => dr.sites path rule occ (.textLit l) t true all []
  | .kv occ k v cut, .kv dr => dr.sites path rule occ k v cut all []
  | _, .seq d1 d2 => d1.sites path rule all ++ d2.sites path rule all
  | _, .altL d' | _, .altR _ d' => d'.sites path rule all
  | .ref n _, .ref _ d' => d'.sites path (some n) all
  | _, .rep dg => dg.sites path rule all
  | _, _ => []

/-- The sites of an entry `occ kt => vt`, from the derivation of its picks
among `kvs` (the members not yet picked, of `all`); `picked` so far. -/
partial def _root_.Cwytch.MapReps.sites {S : Schema} {k v : Ty} {cut : Bool} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : Option (Nat × List (CBOR × CBOR))} (path : Path)
    (rule : Option String) (occ : Occ) (kt vt : Ty) (cut' : Bool) (all : List (CBOR × CBOR))
    (picked : List Nat) (d : MapReps S k v cut allow kvs r) : List Site :=
  match d with
  | .step _ dp dnext =>
    match dp.hit? with
    | some m =>
      -- Where the member is among all of the map's members.
      let i := (all.findIdx? fun (a, _) => CBOR.eqNested (CBOR.depth a + 1) a m.key).getD 0
      m.d.sites (path ++ [.member i m.key]) rule true ++
        dnext.sites path rule occ kt vt cut' all (picked ++ [i])
    | none => dnext.sites path rule occ kt vt cut' all picked
  | _ => [{ path, rule, target := .mapEntry occ kt vt cut' picked }]

/-- The sites of the repetitions of a map group. -/
partial def _root_.Cwytch.MapGReps.sites {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : MapOut} (path : Path) (rule : Option String) (all : List (CBOR × CBOR)) :
    MapGReps S g lo allow kvs r → List Site
  | .step _ dg _ dnext => dg.sites path rule all ++ dnext.sites path rule all
  | .empty _ dg _ => dg.sites path rule all
  | _ => []
end

/-- The sites of a valid value of `S`, read from its derivation. -/
def sites (S : Schema) (v : CBOR) (fuel := defaultFuel) : List Site :=
  match deriveRoot S v fuel with
  | some ⟨true, d⟩ => d.sites [] none true
  | _ => []

end Cwytch.NearMiss
