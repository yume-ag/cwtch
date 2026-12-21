import Cwtch.Generate
import Cwtch.Explain
import Cwtch.Completeness
import Std.Data.HashMap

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
again, and kept only if the validator refuses it. It is then labelled with
the validator's own path and reason, and with where that is from the change:
at it, inside it, at a part enclosing it, or elsewhere (when a choice that
the change made take another branch fails at another part). A kept value
comes with the validator's outcome, `some false`, and so with a proof that
it is not valid.
-/

namespace Cwtch.NearMiss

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
  -- What the bytes hold must be writable too, or the bytes would hold something else.
  | .bytes b, .embedded seq :: p => do
    let w ← modifyAt f (← embeddedValue seq b) p
    if writable w then some (embed seq w) else none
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

/-- A map with the key of its `i`th member changed to `k`. -/
def setKey (i : Nat) (k : CBOR) : CBOR → Option CBOR
  | .map kvs => (kvs[i]?).map fun (_, v) => .map (kvs.set i (k, v))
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
  | .entry occ (some l) t, .entry dr => dr.sites path rule occ (.textLit l) t true all []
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
      let i := (all.findIdx? fun (a, _) => CBOR.eqNested (CBOR.depth a + 1) a m.key).getD 0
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

/-- The sites of a valid value of `S`, read from its derivation. -/
def sites (S : Schema) (v : CBOR) (fuel := defaultFuel) : List Site :=
  match deriveRoot S v fuel with
  | some ⟨true, d⟩ => d.sites [] none true
  | _ => []

/-! ## Mutations -/

/-- What a target is, for reports. -/
def Target.describe : Target → String
  | .kind t => t.brief
  | .prim t => t.brief
  | .control whole _ => whole.brief
  | .bits ctl => s!".bits {ctl.brief}"
  | .cbor seq => if seq then ".cborseq" else ".cbor"
  | .tag num => s!"tag {num.describe}"
  | .arrRun occ t _ _ => s!"{occ.describe}{t.brief} in an array"
  | .repRun occ g _ => s!"{occ.describe}({g.describe}) in an array"
  | .arrEnd _ => "the end of an array"
  | .mapEntry occ k v _ _ => s!"{occ.describe}{k.brief} => {v.brief}"
  | .mapEnd => "the members of a map"

/-- Which kind of item a value is, finer than its major type. -/
def kindOf : CBOR → Nat
  | .uint _ => 0 | .nint _ => 1 | .bytes _ => 2 | .text _ => 3 | .array _ => 4 | .map _ => 5
  | .tag .. => 6 | .float .. => 7 | .bool _ => 8 | .null => 9 | .undefined => 10 | .simple _ => 11

/-- A small item of each kind. -/
def kindPool : List CBOR :=
  [.uint 0, .nint 0, .bytes [], .text "", .array [], .map [], .tag 1 (.uint 0), .float .half 0,
   .bool false, .null, .undefined]

/-- The item of another kind nearest to `v`: the same number of the other
sign, text as bytes, and so on. -/
def nearKind : CBOR → CBOR
  | .uint n => .nint n
  | .nint n => .uint n
  | .text s => .bytes s.toUTF8.toList
  | .bytes b => .text ((String.fromUTF8? ⟨b.toArray⟩).getD "")
  | .array xs => .map (xs.zipIdx.map fun (x, i) => (.uint i, x))
  | .map kvs => .array (kvs.map (·.2))
  | .tag _ w => w
  | .float _ _ => .uint 0
  | .bool b => .uint (if b then 1 else 0)
  | .null => .undefined
  | .undefined => .null
  | .simple _ => .null

/-- The doubles next to the double nearest `n`, and it. -/
def doublesAround (n : Num) : List CBOR :=
  let b := n.toDoubleBits
  [b - 1, b, b + 1].map (.float .double ·)

/-- One tenth, as a double: no narrower float holds it. -/
def tenth : CBOR := .float .double 0x3FB999999999999A

/-- Candidates for an item just outside the primitive type or control `t`,
near `v`, the item that matched it. Some may still match: they are filtered. -/
def outside (t : Ty) (v : CBOR) : List CBOR :=
  match t, v with
  | .uint, _ | .nint, _ | .tstr, _ | .bstr, _ => [nearKind v]
  | .bool, _ => [.null]
  | .null, _ => [.undefined]
  | .undefined, _ => [.null]
  | .intLit i, _ => [CBOR.ofInt (i - 1), CBOR.ofInt (i + 1)]
  | .textLit s, _ => [.text (s ++ "x"), .text (String.ofList s.toList.dropLast)]
  | .bytesLit b, _ => [.bytes (b ++ [0]), .bytes b.dropLast]
  | .boolLit b, _ => [.bool !b]
  | .eqVal c, _ => match c.toInt? with
    | some i => [CBOR.ofInt (i - 1), CBOR.ofInt (i + 1)]
    | none => [nearKind c]
  | .neVal c, _ => [c]
  | .range lo hi, _ => [CBOR.ofInt (lo - 1), CBOR.ofInt (hi + 1)]
  | .rangeOf (.intLit lo) (.intLit hi) incl, _ => [CBOR.ofInt (lo - 1), CBOR.ofInt (if incl then hi + 1 else hi)]
  | .simpleIn lo hi, _ => ([lo - 1, hi + 1].filter fun n => n < 24 || 31 < n && n < 256).map simpleOf
  | .sizeIn lo hi, .bytes b =>
    (if 0 < lo then [.bytes (b.take (lo - 1))] else []) ++ [.bytes (b ++ List.replicate (hi + 1 - b.length) 0)]
  | .sizeIn lo hi, .text _ =>
    (if 0 < lo then [.text (String.ofList (List.replicate (lo - 1) 'a'))] else []) ++
      [.text (String.ofList (List.replicate (hi + 1) 'a'))]
  | .sizeIn _ hi, .uint _ => [.uint (256 ^ hi)]
  | .cmp _ n, .float .. => doublesAround n
  | .cmp op n, _ => match n.toInt? with
    | some k => match op with
      | .lt | .ge => [CBOR.ofInt k, CBOR.ofInt (k - 1)]
      | .le | .gt => [CBOR.ofInt k, CBOR.ofInt (k + 1)]
    | none => doublesAround n
  | .regexp _ _, .text s =>
    [.text "", .text (s ++ "~"), .text ("~" ++ s), .text (String.ofList s.toList.dropLast),
     .text (String.ofList (s.toList.drop 1)), .text (s ++ s)]
  | .floatW w, .float w' bits =>
    if w = .double then [] else tenth :: match w'.value bits with
      | .num m => doublesAround m
      | _ => []
  | .floatLit n, _ => doublesAround n
  | .rangeF lo hi _, _ => doublesAround lo ++ doublesAround hi
  | _, _ => []

/-- What changing an item to `w`, just outside `t`, breaks: for a range or
size, on which side. -/
def outsideKind (t : Ty) (w : CBOR) : String :=
  let side (below : Bool) := if below then "below-range" else "above-range"
  match t with
  | .range lo _ | .rangeOf (.intLit lo) _ _ => side ((w.toInt?.getD lo) < lo)
  | .simpleIn lo _ => side ((w.simpleNum?.getD lo) < lo)
  | .rangeF lo _ _ => match w with
    | .float wd bits => side ((wd.value bits).compare (.num lo) == some .lt)
    | _ => "range"
  | .rangeOf .. => "range"
  | .sizeIn lo _ =>
    let n := match w with
      | .bytes b => b.length
      | .text s => s.utf8ByteSize
      | .uint n => byteLen n
      | _ => lo
    if n < lo then "too-short" else "too-long"
  | .intLit _ | .textLit _ | .bytesLit _ | .boolLit _ | .eqVal _ | .neVal _ | .floatLit _ => "literal"
  | .cmp .. => "comparison"
  | .regexp .. => "regexp"
  | .floatW _ => "float"
  | _ => "kind"

/-- A change to a valid value, made at one site to break it there: the kind
of change, and the value changed. -/
structure Mutation where
  kind : String
  site : Site
  value : CBOR
  deriving Inhabited

variable (S : Schema) (cfg : Config)

/-- The bit numbers set in a `.bits` value. -/
def bitsSet : CBOR → List Nat
  | .uint n => (List.range (Nat.log2 n + 1)).filter fun i => n.testBit i
  | .bytes b => (b.zipIdx.flatMap fun (x, i) => (List.range 8).filter (x.toNat.testBit ·) |>.map (8 * i + ·))
  | _ => []

/-- `v` with bit `n` set too. -/
def setBit (n : Nat) : CBOR → Option CBOR
  | .uint m => some (.uint (m ||| 2 ^ n))
  | .bytes b =>
    let b := b ++ List.replicate (n / 8 + 1 - b.length) 0
    some (.bytes (b.set (n / 8) (b[n / 8]! ||| (1 <<< (n % 8)).toUInt8)))
  | _ => none

/-- `t`, through up to `d` references to type rules. -/
def deref : Nat → Ty → Ty
  | d + 1, .ref n args => match S.type? n args with
    | some t => deref d t
    | none => .ref n args
  | _, t => t

/-- The mutations of `root` at the site `s`. -/
def mutations (root : CBOR) (s : Site) : Gen (List Mutation) := do
  let some here := valueAt? root s.path | return []
  -- Only changes that can be written: not an integer of 2^64, say.
  let edit (kind : String) (f : CBOR → Option CBOR) : List Mutation :=
    (modifyAt f root s.path).toList.filter writable |>.map fun value => { kind, site := s, value }
  let put (kind : String) (w : CBOR) := edit kind fun _ => some w
  match s.target with
  | .kind _ => return put "kind" (nearKind here) ++ put "kind" (← oneOf (kindPool.filter (kindOf · != kindOf here)))
  | .prim t | .control _ t => return (outside t here).filter (!primMatch t ·) |>.flatMap fun w => put (outsideKind t w) w
  | .bits ctl =>
    let top := (bitsSet here).foldl max 0 + 8
    let bad := (List.range (top + 1)).filter fun n => !(bitsSet here).contains n && !accepts S cfg ctl (.uint n)
    return match bad.head? with
      | some n => edit "bits" (setBit n)
      | none => []
  | .cbor _ => return match here with
    | .bytes b => put "cbor" (.bytes [0x1c]) ++ (if b.isEmpty then [] else put "cbor" (.bytes b.dropLast))
    | _ => []
  | .tag num => return match here with
    | .tag n w =>
      ([n + 1, n - 1].filter (fun m => m != n && !primMatch num (.uint m))).flatMap (put "tag" <| .tag · w) ++
        put "untagged" w
    | _ => []
  | .arrRun occ _ start count =>
    return (if count == occ.lo && 0 < count then edit "too-few" (dropItems (start + count - 1) 1) else []) ++
      (if occ.hi == some count && 0 < count then
        edit "too-many" fun a => match a with
          | .array xs => xs[start + count - 1]? >>= fun x => insertItems (start + count) [x] a
          | _ => none
      else [])
  | .repRun occ _ spans =>
    let n := spans.length
    return match spans.getLast? with
      | some (start, len) =>
        (if n == occ.lo then edit "too-few" (dropItems start len) else []) ++
          (if occ.hi == some n then
            edit "too-many" fun a => match a with
              | .array xs => insertItems (start + len) ((xs.drop start).take len) a
              | _ => none
          else [])
      | none => []
  | .arrEnd n => return match here with
    | .array xs => edit "left-over" (insertItems n [xs.getLast?.getD .null])
    | _ => []
  | .mapEntry occ k _ _ picked =>
    let missing := match picked.getLast? with
      | some i => if picked.length == occ.lo then edit "missing" (dropMember i) else []
      | none => []
    let tooMany ← match here, picked.getLast? with
      | .map kvs, some i =>
        if occ.hi == some picked.length then do
          let key ← (some <$> Gen.ty S cfg 8 k) <|> pure none
          pure <| match key with
            | some key =>
              if CBOR.keysDistinct (kvs ++ [(key, .null)]) then edit "too-many" (addMember key (kvs[i]!.2)) else []
            | none => []
        else pure []
      | _, _ => pure []
    -- A key the entry doesn't accept, for one of the members it picked.
    let key := match here, picked.getLast? with
      | .map kvs, some i =>
        let others := kvs.eraseIdx i
        (outside (deref S 8 k) kvs[i]!.1).filter (fun a => !primMatch (deref S 8 k) a &&
            CBOR.keysDistinct (others ++ [(a, .null)]))
          |>.flatMap fun a => edit "key" (setKey i a)
      | _, _ => []
    return missing ++ tooMany ++ key
  | .mapEnd => return match here with
    | .map kvs =>
      let top := kvs.foldl (fun m (k, _) => match k with | .uint n => max m (n + 1) | _ => m) 0
      let fresh := [CBOR.uint top, .text "unexpected"].filter fun key => CBOR.keysDistinct (kvs ++ [(key, .null)])
      fresh.flatMap (fun key => edit "not-allowed" (addMember key .null)) ++
        match kvs.head? with
        | some (key, w) => edit "duplicate-key" (addMember key w)
        | none => []
    | _ => []

/-! ## Checking -/

/-- Where the validator's first failure is, from where the change was made. -/
inductive Relation where
  /-- At the part changed. -/
  | at_
  /-- Inside it. -/
  | inside
  /-- At a part enclosing it: a container, or a choice the part was in. -/
  | above
  /-- Somewhere else: the change made a choice take another branch, which
  fails at another part (a variant's leading number changed, say). -/
  | elsewhere
  deriving BEq, Inhabited, Repr

def Relation.name : Relation → String
  | .at_ => "at" | .inside => "inside" | .above => "above" | .elsewhere => "elsewhere"

/-- Whether the path labelled `b` is the one labelled `a` or goes into it. -/
def under (a b : String) : Bool :=
  b.startsWith a && match (b.toList.drop a.length).head? with
    | none => true
    | some c => c == '[' || c == '#' || c == '<'

def relation (changed failed : String) : Relation :=
  if changed == failed then .at_
  else if under changed failed then .inside
  else if under failed changed then .above
  else .elsewhere

/-- A near miss: a valid value with one change, which the validator refuses. -/
structure Case where
  value : CBOR
  /-- What the change meant to break. -/
  kind : String
  site : Site
  /-- Where the validator's first failure is, and its reason. -/
  failure : String × String
  relation : Relation
  deriving Inhabited

/-- A refused value is not valid: either a map in it has a key twice, or the
validator's `false` is a derivation of `false` (soundness), and a value has only
one outcome (determinism). -/
theorem not_valid_of_refused {S : Schema} {fuel : Nat} {v : CBOR}
    (h : checkRoot S fuel v = some false) : ¬ Valid S v := by
  rintro ⟨hk, ⟨d⟩⟩
  simp only [checkRoot, hk, if_true] at h
  have := matches_deterministic d ((sound S fuel).1 _ _ _ h)
  simp at this

/-- What happened to the mutations tried. -/
structure Tally where
  tried : Nat := 0
  kept : Nat := 0
  /-- Still valid: the change didn't break anything. -/
  absorbed : Nat := 0
  /-- Of those kept, how many fail somewhere else. -/
  elsewhere : Nat := 0
  /-- The validator ran out of fuel. -/
  unknown : Nat := 0
  /-- The same value as one tried before. -/
  repeated : Nat := 0
  deriving Inhabited, Repr

/-- A kind of change at a kind of site: the rule the site is in, what it
matched (`Target.describe`), and the kind of change. -/
structure Aim where
  rule : String
  target : String
  kind : String
  deriving BEq, Hashable, Inhabited, Repr, Ord

def Mutation.aim (m : Mutation) : Aim :=
  { rule := m.site.rule.getD "", target := m.site.target.describe, kind := m.kind }

/-- What happened to the mutations with one aim. -/
structure Counts where
  /-- Made from the values' sites, whether tried or not. -/
  offered : Nat := 0
  tried : Nat := 0
  kept : Nat := 0
  absorbed : Nat := 0
  deriving Inhabited, Repr, BEq

/-- Near misses of the valid values of `S`, and what happened to the
mutations tried. -/
structure NearMisses (S : Schema) (fuel : Nat) where
  cases : Array { c : Case // checkRoot S fuel c.value = some false ∧ writable c.value = true } := #[]
  tally : Tally := {}
  /-- For each aim, what happened to its mutations. -/
  coverage : Std.HashMap Aim Counts := {}
  /-- How many valid values the near misses were made from. -/
  from_ : Nat := 0

/-- The aims, in order, with what happened to their mutations. -/
def NearMisses.aims {S : Schema} {fuel : Nat} (n : NearMisses S fuel) : List (Aim × Counts) :=
  n.coverage.toList.mergeSort fun a b => compare a.1 b.1 != .gt

/-- The aims some mutation was tried for, none of which was kept: each change
was absorbed, as when an item just outside a range matches another choice.
Some can't be helped (any value is a `tstr / any`); others show a choice or
an entry that never decides anything. -/
def NearMisses.missed {S : Schema} {fuel : Nat} (n : NearMisses S fuel) : List (Aim × Counts) :=
  n.aims.filter fun (_, c) => 0 < c.tried && c.kept == 0

theorem NearMisses.not_valid {S : Schema} {fuel : Nat} (n : NearMisses S fuel) (i : Fin n.cases.size) :
    ¬ Valid S n.cases[i].1.value := not_valid_of_refused n.cases[i].2.1

/-- Every near miss, written as CBOR, reads back as itself. -/
theorem NearMisses.decode {S : Schema} {fuel : Nat} (n : NearMisses S fuel) (i : Fin n.cases.size) :
    CBOR.decode (CBOR.encodeBytes n.cases[i].1.value) = .ok n.cases[i].1.value :=
  decode_of_writable n.cases[i].2.2

/-- A run of near misses so far. -/
structure Run (S : Schema) (fuel : Nat) where
  out : NearMisses S fuel := {}
  /-- The encodings of the values tried. -/
  seen : Std.HashSet (List UInt8) := {}
  /-- How many cases of each kind were kept: kinds kept less often are tried
  first. -/
  byKind : Std.HashMap String Nat := {}

/-- Count `m` for its aim. -/
def Run.count {S : Schema} {fuel : Nat} (r : Run S fuel) (m : Mutation) (f : Counts → Counts) : Run S fuel :=
  { r with out.coverage := r.out.coverage.alter m.aim fun c => some (f (c.getD {})) }

/-- Try the mutation `m`: whether it was kept. -/
def Run.try {S : Schema} {fuel : Nat} (r : Run S fuel) (m : Mutation) : Run S fuel × Bool :=
  let bytes := CBOR.encode m.value
  if r.seen.contains bytes then ({ r with out.tally.repeated := r.out.tally.repeated + 1 }, false) else
  -- Not data: an integer of 2^64, say, from one too many bytes for a `uint .size 8`.
  if hw : writable m.value = false then (r, false) else
  let r := { r with seen := r.seen.insert bytes, out.tally.tried := r.out.tally.tried + 1 }
  let r := r.count m fun c => { c with tried := c.tried + 1 }
  match h : checkRoot S fuel m.value with
  | some true =>
    let r := r.count m fun c => { c with absorbed := c.absorbed + 1 }
    ({ r with out.tally.absorbed := r.out.tally.absorbed + 1 }, false)
  | none => ({ r with out.tally.unknown := r.out.tally.unknown + 1 }, false)
  | some false =>
    let failure := (annotate S m.value fuel).firstFailure.getD ("$", "")
    let rel := relation m.site.path.label failure.1
    let r := if rel == .elsewhere then { r with out.tally.elsewhere := r.out.tally.elsewhere + 1 } else r
    let r := r.count m fun c => { c with kept := c.kept + 1 }
    let c : Case := { value := m.value, kind := m.kind, site := m.site, failure, relation := rel }
    ({ r with out.cases := r.out.cases.push ⟨c, h, by simpa using hw⟩, out.tally.kept := r.out.tally.kept + 1,
              byKind := r.byKind.insert m.kind (r.byKind.getD m.kind 0 + 1) }, true)

/-- `count` near misses of `S`, from a seed. They are made from `count`
valid values (or as many as there are), taking turns: on each turn, a value
tries its mutations, of the kinds kept least often so far first, until one is
kept. -/
def nearMisses (S : Schema) (cfg : Config) (seed count : Nat) : NearMisses S cfg.fuel := Id.run do
  let valid := (Gen.generate S cfg seed count).valid
  -- Each value's mutations, in a random order.
  let mut rng : SplitMix := ⟨seed.toUInt64 + 1⟩
  let mut queues : Array (List Mutation) := #[]
  for v in valid do
    let make : Gen (List Mutation) := do shuffle (← (sites S v.1 cfg.fuel).flatMapM (mutations S cfg v.1))
    let (ms, st) := make.run.run { rng, steps := cfg.steps }
    rng := st.rng
    queues := queues.push (ms.getD [])
  let mut r : Run S cfg.fuel := { out.from_ := valid.size }
  for ms in queues do
    for m in ms do
      r := r.count m fun c => { c with offered := c.offered + 1 }
  while r.out.cases.size < count && queues.any (!·.isEmpty) do
    for i in [0:queues.size] do
      let mut ms := queues[i]!.mergeSort fun a b => r.byKind.getD a.kind 0 ≤ r.byKind.getD b.kind 0
      while r.out.cases.size < count do
        match ms with
        | [] => break
        | m :: rest =>
          ms := rest
          let (r', kept) := r.try m
          r := r'
          if kept then break
      queues := queues.set! i ms
  return r.out

end Cwtch.NearMiss
