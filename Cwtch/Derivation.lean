import Cwtch.Soundness
import Cwtch.CBOR.Decode
import Cwtch.CBOR.Diag

/-!
# Derivations

What the rest of Cwtch reads from the validator's derivations (`derive`,
`deriveRoot`, ADR 0009), and paths into a value, which say where each part of
a derivation is:

* accessors: the alternatives a choice tried, the items a repetition took, the
  member a map pick took or stopped at;
* paths into a value (`Path`), and the part of a value at a path;
* the *sites* of a valid value: each part of it with what it matched, read
  from its derivation. Near misses (`NearMiss`) change a value at a site;
  strict decoding (`Strict`) checks the CBOR held by the byte strings that
  matched `.cbor`.
-/

namespace Cwtch

/-! ## Keys in labels -/

def shorten (s : String) (n : Nat := 60) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- A map key in a message. -/
def keyText (k : CBOR) : String := shorten (CBOR.toDiag k) 30

def keyLabel (k : CBOR) : String := s!"[{keyText k}]"

/-! ## Reading derivations -/

/-- The alternatives a choice tried, flattened, each with its derivation. -/
partial def Matches.altLeaves {S : Schema} {t : Ty} {v : CBOR} {b : Bool} :
    Matches S t v b → List ((t' : Ty) × (b' : Bool) × Matches S t' v b')
  | .altR d1 d2 => d1.altLeaves ++ d2.altLeaves
  | d => [⟨_, _, d⟩]

/-- The first bit a derivation of `.bits` finds not allowed. -/
def BitsOk.firstBad? {S : Schema} {ctl : Ty} {ns : List Nat} {r : Bool} : BitsOk S ctl ns r → Option Nat
  | .nil => none
  | .ok _ d => d.firstBad?
  | .bad (n := n) _ => some n

/-- The items a repeated entry took, and the item that stopped it, if one did. -/
partial def ArrReps.items {S : Schema} {t : Ty} {allow : Option Nat} {xs : List CBOR} {k : Nat}
    {rest : List CBOR} : ArrReps S t allow xs k rest →
      List ((x : CBOR) × Matches S t x true) × Option ((x : CBOR) × Matches S t x false)
  | .full | .nil _ => ([], none)
  | .stop _ dx => ([], some ⟨_, dx⟩)
  | .step _ dx d => let (is, s) := d.items; (⟨_, dx⟩ :: is, s)

/-- A member a pick looked at: where it is among the members it picked from,
and the derivation for its value against the entry's value type. -/
structure PickedMember (S : Schema) (v : Ty) (ok : Bool) where
  idx : Nat
  key : CBOR
  value : CBOR
  d : Matches S v value ok

def PickedMember.shift {S : Schema} {v : Ty} {ok : Bool} (m : PickedMember S v ok) :
    PickedMember S v ok := { m with idx := m.idx + 1 }

/-- The member a pick took. -/
def MapPick.hit? {S : Schema} {k v : Ty} {cut : Bool} {kvs : List (CBOR × CBOR)} {r : PickOut} :
    MapPick S k v cut kvs r → Option (PickedMember S v true)
  | .hit (a := a) _ dv => some ⟨0, a, _, dv⟩
  | .skipKey _ d | .skipValue _ _ d => d.hit?.map (·.shift)
  | _ => none

/-- The member whose key matched, with a cut, but whose value didn't. -/
def MapPick.cutAt? {S : Schema} {k v : Ty} {cut : Bool} {kvs : List (CBOR × CBOR)} {r : PickOut} :
    MapPick S k v cut kvs r → Option (PickedMember S v false)
  | .cut (a := a) _ dv => some ⟨0, a, _, dv⟩
  | .skipKey _ d | .skipValue _ _ d => d.cutAt?.map (·.shift)
  | _ => none

/-- The first member whose key matched but whose value didn't: for a pick
that found nothing, the likely culprit. -/
def MapPick.culprit? {S : Schema} {k v : Ty} {cut : Bool} {kvs : List (CBOR × CBOR)} {r : PickOut} :
    MapPick S k v cut kvs r → Option (PickedMember S v false)
  | .skipValue (a := a) _ dv _ => some ⟨0, a, _, dv⟩
  | .skipKey _ d => d.culprit?.map (·.shift)
  | _ => none

namespace Derivation

/-! ## Paths into a value

A path is data: it says which item, member, tag content or embedded value to
step into at each level. Rendering it, as `$[1]["fee"]#6.24<cbor>`, is for
people; places are compared as paths, never as rendered labels, which shorten
long keys.
-/

/-- One step into a value. -/
inductive Step where
  /-- An item of an array. -/
  | item (i : Nat)
  /-- The value of the `i`th member of a map, whose key is `k`. -/
  | member (i : Nat) (k : CBOR)
  /-- The key of the `i`th member of a map, `k`. -/
  | key (i : Nat) (k : CBOR)
  /-- What a tag, numbered `n`, holds. -/
  | tagged (n : Nat)
  /-- What a byte string holds, as `.cbor` reads it (as an array with `seq`). -/
  | embedded (seq : Bool)
  deriving Inhabited

/-- Two steps go to the same place: a member (or its key) is known by its
index, and its key is there to label it. -/
instance : BEq Step where
  beq
    | .item i, .item j | .member i _, .member j _ | .key i _, .key j _ | .tagged i, .tagged j => i == j
    | .embedded s, .embedded t => s == t
    | _, _ => false

abbrev Path := List Step

/-- A step as `Explain` labels the parts of a value: `[1]`, `["fee"]`,
`#6.24`, `<cbor>`. Keys are shortened, unless `full`. -/
def Step.label (full : Bool := false) : Step → String
  | .item i => s!"[{i}]"
  | .member _ k => if full then s!"[{CBOR.toDiag k}]" else keyLabel k
  | .key _ k => s!"<key {if full then CBOR.toDiag k else keyText k}>"
  | .tagged n => s!"#6.{n}"
  | .embedded _ => "<cbor>"

/-- A path as `Explain` labels the parts of a value: `$[1]["fee"]#6.24<cbor>`.
Keys are shortened, unless `full`. -/
def Path.label (p : Path) (full : Bool := false) : String :=
  p.foldl (init := "$") fun s step => s ++ step.label full

/-- Where the member with key `k` is among the members `kvs` of a map, whose
keys are distinct. -/
def memberIdx (kvs : List (CBOR × CBOR)) (k : CBOR) : Nat :=
  (kvs.findIdx? fun (a, _) => CBOR.eqNested (CBOR.depth a + 1) a k).getD 0

/-- What a byte string holds, if `.cbor` (or `.cborseq`, as an array) can read
it. -/
def embeddedValue (seq : Bool) (b : List UInt8) : Option CBOR := CBOR.decodeContent seq b

/-- The part of `v` at `p`. -/
def valueAt? : CBOR → Path → Option CBOR
  | v, [] => some v
  | .array xs, .item i :: p => xs[i]? >>= (valueAt? · p)
  | .map kvs, .member i _ :: p => kvs[i]? >>= fun (_, w) => valueAt? w p
  | .map kvs, .key i _ :: p => kvs[i]? >>= fun (k, _) => valueAt? k p
  | .tag _ w, .tagged _ :: p => valueAt? w p
  | .bytes b, .embedded seq :: p => embeddedValue seq b >>= (valueAt? · p)
  | _, _ => none

/-! ## Sites -/

/-- What a part of a valid value matched, which a change can make fail. -/
inductive Target where
  /-- The part matched `t` (it is the whole of what the part matched): a value
  of another kind should fail. -/
  | kind (t : Ty)
  /-- The part matched the primitive type or control `t`: a value just
  outside it should fail. -/
  | prim (t : Ty)
  /-- The part matched `whole`, a type with a control `c` that is primitive
  (`.size`, `.lt`, `.regexp`, ...): a value just outside `c` should fail. -/
  | control (whole c : Ty)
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
partial def _root_.Cwtch.Matches.sites {S : Schema} {t : Ty} {v : CBOR} {b : Bool} (path : Path)
    (rule : Option String) (top : Bool) (d : Matches S t v b) : List Site :=
  let site (target : Target) : Site := { path, rule, target }
  let here := if top then [site (.kind t)] else []
  here ++ match t, v, d with
  | .any, _, .prim _ => []
  | _, _, .prim _ => [site (.prim t)]
  | .cborOf _ seq, _, .cbor _ _ dw => site (.cbor seq) :: dw.sites (path ++ [.embedded seq]) rule true
  | .ref n _, _, .ref _ d' => d'.sites path (some n) false
  | _, _, .altL d' => d'.sites path rule false
  | _, _, .altR _ d2 => d2.sites path rule false
  | _, .array xs, .array da =>
    let (sites, _) := da.sites path rule 0
    sites ++ [site (.arrEnd xs.length)]
  | _, .map kvs, .map dm => dm.sites path rule kvs ++ [site .mapEnd]
  | .tagIn num _, .tag n _, .tagIn _ dw => site (.tag num) :: dw.sites (path ++ [.tagged n]) rule true
  | .and _ c, _, .and d1 d2 =>
    d1.sites path rule false ++ if c.isPrim then [site (.control t c)] else d2.sites path rule false
  | .bitsOf ctl, _, .bits _ _ => [site (.bits ctl)]
  | _, _, _ => []

/-- The sites of the derivation of an array group, `offset` items in, and how
many items it took. -/
partial def _root_.Cwtch.ArrMatch.sites {S : Schema} {g : Group} {xs : List CBOR} {o : Option (List CBOR)}
    (path : Path) (rule : Option String) (offset : Nat) (d : ArrMatch S g xs o) : List Site × Nat :=
  match g, d with
  | .entry occ t, .entry dr | .kv occ _ t _, .kv dr => entrySites path rule occ t offset dr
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
partial def _root_.Cwtch.ArrGReps.sites {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat} {xs : List CBOR}
    {r : Option (List CBOR)} (path : Path) (rule : Option String) (offset : Nat) :
    ArrGReps S g lo allow xs r → List Site × List (Nat × Nat)
  | .step _ dg _ dnext =>
    let (s1, n) := dg.sites path rule offset
    let (s2, spans) := dnext.sites path rule (offset + n)
    (s1 ++ s2, (offset, n) :: spans)
  | .empty _ dg _ => ((dg.sites path rule offset).1, [])
  | _ => ([], [])

/-- The sites of the derivation of a map group. -/
partial def _root_.Cwtch.MapMatch.sites {S : Schema} {g : Group} {kvs : List (CBOR × CBOR)} {r : MapOut}
    (path : Path) (rule : Option String) (all : List (CBOR × CBOR)) (d : MapMatch S g kvs r) : List Site :=
  match g, d with
  | .kv occ k v cut, .kv dr => dr.sites path rule occ k v cut all []
  | _, .seq d1 d2 => d1.sites path rule all ++ d2.sites path rule all
  | _, .altL d' | _, .altR _ d' => d'.sites path rule all
  | .ref n _, .ref _ d' => d'.sites path (some n) all
  | _, .rep dg => dg.sites path rule all
  | _, _ => []

/-- The sites of an entry `occ kt => vt`, from the derivation of its picks
among `kvs` (the members not yet picked, of `all`); `picked` so far. -/
partial def _root_.Cwtch.MapReps.sites {S : Schema} {k v : Ty} {cut : Bool} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : Option (Nat × List (CBOR × CBOR))} (path : Path)
    (rule : Option String) (occ : Occ) (kt vt : Ty) (cut' : Bool) (all : List (CBOR × CBOR))
    (picked : List Nat) (d : MapReps S k v cut allow kvs r) : List Site :=
  match d with
  | .step _ dp dnext =>
    match dp.hit? with
    | some m =>
      -- Where the member is among all of the map's members.
      let i := memberIdx all m.key
      m.d.sites (path ++ [.member i m.key]) rule true ++
        dnext.sites path rule occ kt vt cut' all (picked ++ [i])
    | none => dnext.sites path rule occ kt vt cut' all picked
  | _ => [{ path, rule, target := .mapEntry occ kt vt cut' picked }]

/-- The sites of the repetitions of a map group. -/
partial def _root_.Cwtch.MapGReps.sites {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : MapOut} (path : Path) (rule : Option String) (all : List (CBOR × CBOR)) :
    MapGReps S g lo allow kvs r → List Site
  | .step _ dg _ dnext => dg.sites path rule all ++ dnext.sites path rule all
  | .empty _ dg _ => dg.sites path rule all
  | _ => []
end

/-- The derivation of a value the validator accepts. -/
def ofAccepted {S : Schema} {fuel : Nat} {v : CBOR} (h : checkRoot S fuel v = some true) :
    Matches S (.ref S.root []) v true :=
  (sound S fuel).1 _ _ _ (checkRoot_eq_true.1 h).2

/-- The sites of a value of `S`, read from its derivation that it is valid. -/
def sites {S : Schema} {v : CBOR} (d : Matches S (.ref S.root []) v true) : List Site :=
  d.sites [] none true

end Derivation

end Cwtch
