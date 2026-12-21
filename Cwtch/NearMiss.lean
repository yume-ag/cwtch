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

open Gen Derivation

/-- A value as `.cbor` (or `.cborseq`, from an array) holds it. -/
def embed (seq : Bool) : CBOR → CBOR
  | .array xs => if seq then .bytes (xs.flatMap CBOR.encode) else .bytes (CBOR.encode (.array xs))
  | v => .bytes (CBOR.encode v)


/-- `v` with the part at `p` changed by `f`, if `p` is in `v` and `f` applies. -/
def modifyAt (f : CBOR → Option CBOR) : CBOR → Path → Option CBOR
  | v, [] => f v
  | .array xs, .item i :: p => do
    let x ← xs[i]?
    return .array (xs.set i (← modifyAt f x p))
  | .map kvs, .member i _ :: p => do
    let (k, w) ← kvs[i]?
    return .map (kvs.set i (k, ← modifyAt f w p))
  | .map kvs, .key i _ :: p => do
    let (k, w) ← kvs[i]?
    return .map (kvs.set i (← modifyAt f k p, w))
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

/-! ## Mutations -/

/-- What a target is, for reports. -/
def _root_.Cwtch.Derivation.Target.describe : Target → String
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
  -- No string longer than `maxLen` bytes, and no integer wider than 8 bytes,
  -- which can't be written.
  | .sizeIn lo hi, .bytes b =>
    (if 0 < lo then [.bytes (b.take (lo - 1))] else []) ++
      (if hi < maxLen then [.bytes (b ++ List.replicate (hi + 1 - b.length) 0)] else [])
  | .sizeIn lo hi, .text _ =>
    (if 0 < lo && lo ≤ maxLen then [.text (String.ofList (List.replicate (lo - 1) 'a'))] else []) ++
      (if hi < maxLen then [.text (String.ofList (List.replicate (hi + 1) 'a'))] else [])
  | .sizeIn _ hi, .uint _ => if hi < 8 then [.uint (256 ^ hi)] else []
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
  /-- Built only when the mutation is tried. -/
  value : Thunk CBOR
  deriving Inhabited

/-- Whether `v`, with the part at `p` replaced by `w`, can be written, where
`v` can be and `p` holds no embedded CBOR: the rest of `v` is as it was, so
only `w` and how deep it is matter. -/
def writableAt (p : Path) (w : CBOR) : Bool :=
  CBOR.encodable w && decide (p.length + CBOR.depth w ≤ CBOR.maxDepth)

/-- The mutation of the writable value `root` that changes the part `here`,
at the site `s`, by `f`, if `f` applies and the result can be written. It is
built only when tried. -/
def Mutation.of (root here : CBOR) (s : Site) (kind : String) (f : CBOR → Option CBOR) : List Mutation :=
  -- In embedded CBOR, writing the part again decides what is there: build it.
  if s.path.any (· matches .embedded _) then
    (modifyAt f root s.path).toList.filter writable |>.map fun v => { kind, site := s, value := Thunk.pure v }
  else match f here with
    | some w =>
      if writableAt s.path w then
        [{ kind, site := s, value := Thunk.mk fun _ => (modifyAt (fun _ => some w) root s.path).getD root }]
      else []
    | none => []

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
  let edit := Mutation.of root here s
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

/-- Where the part at `failed` is from the part at `changed`. -/
def relation (changed failed : Path) : Relation :=
  if changed == failed then .at_
  else if changed.isPrefixOf failed then .inside
  else if failed.isPrefixOf changed then .above
  else .elsewhere

/-- A near miss: a valid value with one change, which the validator refuses. -/
structure Case where
  value : CBOR
  /-- What the change meant to break. -/
  kind : String
  site : Site
  /-- Where the validator's first failure is, and its reason. -/
  failure : Path × String
  relation : Relation
  deriving Inhabited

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

/-- Count `m` for its aim. -/
def NearMisses.count {S : Schema} {fuel : Nat} (r : NearMisses S fuel) (m : Mutation) (f : Counts → Counts) :
    NearMisses S fuel :=
  { r with coverage := r.coverage.alter m.aim fun c => some (f (c.getD {})) }

/-- Try the mutation `m`: whether it was kept. -/
def NearMisses.try {S : Schema} {fuel : Nat} (r : NearMisses S fuel) (m : Mutation) : NearMisses S fuel × Bool :=
  let value := m.value.get
  -- Not data: an integer of 2^64, say. `Mutation.of` made only writable ones.
  if hw : writable value = false then (r, false) else
  let r := { r with tally.tried := r.tally.tried + 1 }
  let r := r.count m fun c => { c with tried := c.tried + 1 }
  match h : checkRoot S fuel value with
  | some true =>
    let r := r.count m fun c => { c with absorbed := c.absorbed + 1 }
    ({ r with tally.absorbed := r.tally.absorbed + 1 }, false)
  | none => ({ r with tally.unknown := r.tally.unknown + 1 }, false)
  | some false =>
    let failure := (annotate S value fuel).firstFailureAt.getD ([], "")
    let rel := relation m.site.path failure.1
    let r := if rel == .elsewhere then { r with tally.elsewhere := r.tally.elsewhere + 1 } else r
    let r := r.count m fun c => { c with kept := c.kept + 1 }
    let c : Case := { value, kind := m.kind, site := m.site, failure, relation := rel }
    ({ r with cases := r.cases.push ⟨c, h, by simpa using hw⟩, tally.kept := r.tally.kept + 1 }, true)

/-- `count` near misses of `S`, from a seed. They are made from `count`
valid values (or as many as there are), taking turns (`takeTurns`): on each
turn, a value tries its mutations, of the kinds kept least often so far
first, until one is kept. -/
def nearMisses (S : Schema) (cfg : Config) (seed count : Nat) : NearMisses S cfg.fuel := Id.run do
  let valid := (Gen.generate S cfg seed count).valid
  -- Each value's mutations, in a random order.
  let mut rng : SplitMix := ⟨seed.toUInt64 + 1⟩
  let mut queues : Array (List Mutation) := #[]
  for v in valid do
    let make : Gen (List Mutation) := do shuffle (← (sites (Generated.derivation v)).flatMapM (mutations S cfg v.1))
    let (ms, st) := make.run.run { rng, steps := cfg.steps }
    rng := st.rng
    queues := queues.push (ms.getD [])
  let mut r : NearMisses S cfg.fuel := { from_ := valid.size }
  for ms in queues do
    for m in ms do
      r := r.count m fun c => { c with offered := c.offered + 1 }
  return takeTurns queues (·.kind) (CBOR.encode ·.value.get) (count ≤ ·.cases.size)
    (fun r => { r with tally.repeated := r.tally.repeated + 1 }) NearMisses.try r

end Cwtch.NearMiss
