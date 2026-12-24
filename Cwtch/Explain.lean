import Cwtch.Derivation
import Cwtch.Json
import Cwtch.CBOR.Diag

/-!
# Annotated data

`annotate S v` gives a tree shaped like the data item `v`, saying, for each
part of it, which rules and type of `S` it was matched against, and whether
it matched:

* `✓`: it matched;
* `✗`: it didn't, and why (a leaf that doesn't fit, a repetition that ran
  short, a leftover item or map member, a cut, bytes that don't decode);
* `·`: not checked, because matching had already failed before it.

Map members show the key type of the entry that picked them.

The tree is the derivation of the validator's outcome (`deriveRoot`, ADR
0009), rendered: each node's status, what it was matched against, which entry
consumed which items and where a repetition stopped are what the semantics
says happened, not a reconstruction. What the tree *highlights* is a choice
made on top of it (which failing alternative to show, which leftover item to
blame on which repetition, which member is the likely culprit for a missing
entry), as is the wording. When the validator runs out of fuel there is no
derivation, and the tree is a single node saying so.

`explain S v` is the tree when `v` is invalid, and `none` otherwise;
`explain_eq_none` proves that it comes exactly with a rejection.
-/

namespace Cwtch

open Derivation

inductive Status where
  | ok
  | fail (msg : String)
  | unchecked
  deriving Inhabited

structure Annot where
  /-- Where this part is in its parent: `$`, `[3]`, `["fee"]`, `#6.24`, `<cbor>`. -/
  label : String
  /-- The step from its parent to this part, which `label` renders: `none` at
  the root, and for a summary of parts (`…`). -/
  step : Option Step := none
  /-- The value, briefly. -/
  value : String
  /-- For a map member, the key type of the entry that picked it. -/
  key : Option String := none
  /-- The rules entered to reach the type, outermost first. -/
  rules : List String := []
  /-- The type matched against, if this part was checked. -/
  ty : Option String := none
  status : Status
  children : List Annot := []
  deriving Inhabited

def Annot.failed (a : Annot) : Bool := a.status matches .fail _

/-- The label of the part reached by `step`, or of the root. -/
def stepLabel : Option Step → String
  | none => "$"
  | some s => s.label

/-! ## Describing types and data -/

def plural (n : Nat) (one : String) (many : String := one ++ "s") : String :=
  s!"{n} {if n == 1 then one else many}"

/-- A data item, briefly. -/
def CBOR.short (v : CBOR) : String :=
  match v with
  | .bytes b => s!"{shorten (CBOR.toDiag v) 40} ({plural b.length "byte"})"
  | .text s => s!"{shorten (CBOR.toDiag v) 40} ({plural s.utf8ByteSize "byte"})"
  | .array xs => s!"[…] ({plural xs.length "item"})"
  | .map kvs => s!"\{…} ({plural kvs.length "entry" "entries"})"
  | .tag n _ => s!"{n}(…)"
  | _ => shorten (CBOR.toDiag v) 40

def Occ.describe (o : Occ) : String :=
  match o.lo, o.hi with
  | 1, some 1 => ""
  | 0, some 1 => "? "
  | 0, none => "* "
  | 1, none => "+ "
  | lo, hi => s!"{lo}*{(hi.map toString).getD ""} "

/-- Whether `s` can be written as a bareword (an `id` of RFC 8610 Appendix B). -/
def isBareword (s : String) : Bool :=
  let start (c : Char) := c.isAlpha || c == '@' || c == '_' || c == '$'
  match s.toList with
  | [] => false
  | c :: cs => start c && (cs.getLast?.all fun e => start e || e.isDigit) &&
      cs.all fun c => start c || c.isDigit || c == '-' || c == '.'

/-- The bareword a map key is written as, `label` in `label: t`: a text key with
a cut, whose text can be a bareword. -/
def bareKey? : Ty → Bool → Option String
  | .textLit l, true => if isBareword l then some l else none
  | _, _ => none

mutual
/-- A type, in CDDL notation. -/
partial def Ty.describe : Ty → String
  | .any => "any"
  | .nothing n => s!"{n} (no choices)"
  | .eqVal c => CBOR.toDiag c
  | .simpleIn lo hi => if lo == hi then s!"simple({lo})" else s!"simple({lo}) .. simple({hi})"
  | .uint => "uint"
  | .nint => "nint"
  | .tstr => "tstr"
  | .bstr => "bstr"
  | .bool => "bool"
  | .null => "null"
  | .undefined => "undefined"
  | .intLit i => toString i
  | .textLit s => s.quote
  | .bytesLit b => CBOR.toDiag (.bytes b)
  | .boolLit b => toString b
  | .range lo hi => s!"{lo}..{hi}"
  | .rangeOf lo hi incl => s!"{lo.describe}{if incl then ".." else "..."}{hi.describe}"
  | .ref n [] => n
  | .ref n args => n ++ "<" ++ ", ".intercalate (args.map Ty.describe) ++ ">"
  | .param i => s!"(parameter {i})"
  | .alt a b => s!"{a.describe} / {b.describe}"
  | .array g => "[" ++ g.describe ++ "]"
  | .map g => "{" ++ g.describe ++ "}"
  | .tag n t => s!"#6.{n}({t.describe})"
  | .tagIn num t => s!"#6.<{num.describe}>({t.describe})"
  -- A control prints as what it adds to its target: `uint .size 3`.
  | .and a c => match c.controlText? with
    | some s => s!"{a.describe} {s}"
    | none => s!"{a.describe} .and {c.describe}"
  | c@(.cmp ..) => s!"(number {c.controlText?.getD ""})"
  | c@(.regexp ..) => s!"(tstr {c.controlText?.getD ""})"
  | c@(.sizeIn ..) | c@(.cborOf ..) | c@(.bitsOf ..) | c@(.neVal _) => s!"(any {c.controlText?.getD ""})"
  | .floatW w => w.name
  | .floatLit n => n.shortest .double
  | .rangeF lo hi incl => s!"{lo.shortest .double}{if incl then ".." else "..."}{hi.shortest .double}"

/-- What a control adds to its target, such as `.size 3`, if `t` is one. -/
partial def Ty.controlText? : Ty → Option String
  | .sizeIn lo hi => some s!".size {if lo == hi then toString lo else s!"({lo}..{hi})"}"
  | .cborOf i seq => some s!".{if seq then "cborseq" else "cbor"} {i.describe}"
  | .bitsOf c => some s!".bits {c.describe}"
  -- An integer controller prints as one; a float one as the shortest decimal
  -- for its double.
  | .cmp op n => some s!".{op.name} {match n.toInt? with | some i => toString i | none => n.shortest .double}"
  | .regexp p _ => some s!".regexp {p.quote}"
  | .eqVal c => some s!".eq {CBOR.toDiag c}"
  | .neVal c => some s!".ne {CBOR.toDiag c}"
  | _ => none

partial def Group.describe : Group → String
  | .empty => ""
  | .entry o t => o.describe ++ t.describe
  | .kv o k v cut =>
    if let some l := bareKey? k cut then s!"{o.describe}{l}: {v.describe}" else
    match k, cut with
    | .intLit _, true | .textLit _, true | .bytesLit _, true => s!"{o.describe}{k.describe}: {v.describe}"
    | _, _ => s!"{o.describe}{k.describe} {if cut then "^ " else ""}=> {v.describe}"
  | .seq a b => s!"{a.describe}, {b.describe}"
  | .alt a b => s!"{a.describe} // {b.describe}"
  | .rep o g => s!"{o.describe}({g.describe})"
  | .ref n [] => n
  | .ref n args => n ++ "<" ++ ", ".intercalate (args.map Ty.describe) ++ ">"
end

/-- A type, briefly. -/
def Ty.brief (t : Ty) : String := shorten t.describe

def outOfFuelMsg : String :=
  "out of fuel: the schema nests too deeply here, or refers to itself without end"

def unchecked (step : Step) (v : CBOR) : Annot :=
  { label := step.label, step, value := v.short, status := .unchecked }

/-- Where a map in `v` has a key twice (ADR 0011), as annotated data reached
by `step`: the parts on the way down, failing, and the map, saying which key.
`none` if every map in `v` has distinct keys. -/
partial def dupAnnot? (step : Option Step) (v : CBOR) : Option Annot :=
  let node (msg : String) (children : List Annot := []) : Annot :=
    { label := stepLabel step, step, value := v.short, status := .fail msg, children }
  let inside (c : Option Annot) := c.map fun a => node "" [a]
  match v with
  | .array xs => inside (xs.zipIdx.findSome? fun (x, i) => dupAnnot? (some (.item i)) x)
  | .map kvs =>
    match CBOR.dupKey? kvs with
    | some k =>
      some (node s!"the key {keyText k} appears more than once: a map's keys must be distinct (RFC 8949 §5.6)")
    | none => inside (kvs.zipIdx.findSome? fun ((k, w), i) =>
      dupAnnot? (some (.member i k)) k <|> dupAnnot? (some (.member i k)) w)
  | .tag n w => inside (dupAnnot? (some (.tagged n)) w)
  | _ => none

/-! ## Building the tree

An explanation is the derivation of the validator's outcome (`deriveRoot`),
rendered: what each part was matched against, which entry consumed which
items, and where a repetition stopped are all read from it (ADR 0009). What
is *highlighted* is chosen on top of it: which failing alternative to show,
which leftover item to blame on which repetition, the note about narrower
floats.
-/

/-- Whether matching got past the shape of the data (an array for an array
type, and so on), so that the parts inside it are worth showing. -/
partial def Matches.shapeOk {S : Schema} {t : Ty} {v : CBOR} {b : Bool} : Matches S t v b → Bool
  | .ref _ d => d.shapeOk
  | .array _ | .map .. | .tagIn .. | .cbor .. | .cborUndecodable _ | .cborDup .. => true
  | .andL d => d.shapeOk
  | .and d1 d2 => d1.shapeOk || d2.shapeOk
  | _ => false

/-- A repetition that stopped at an item it doesn't match: the item's index,
the item as the repetition saw it (if it got to it), and what to say if the
item is left over. -/
structure Stop where
  at_ : Nat
  item : Option Annot
  msg : String
  deriving Inhabited

/-- What an array group's derivation says about the items it covers. -/
structure ArrView where
  items : List Annot := []
  /-- How many items the group consumed. -/
  consumed : Nat := 0
  /-- Why the group failed, if it did. -/
  err : Option String := none
  /-- When `err` is that one item doesn't match an entry: its index, and what
  the entry wanted. -/
  wanted : Option (Nat × String) := none
  /-- Repetitions that stopped at an item that doesn't match them. A leftover
  item is explained by them. -/
  stops : List Stop := []
  deriving Inhabited

def ArrView.append (a b : ArrView) : ArrView :=
  { items := a.items ++ b.items, consumed := a.consumed + b.consumed, err := b.err, wanted := b.wanted,
    stops := a.stops ++ b.stops }


/-- What a map group's derivation says about the members: those it picked,
annotated, the members left, and why it failed, if it did. -/
structure MapView where
  members : List Annot := []
  rest : List (CBOR × CBOR) := []
  err : Option String := none
  deriving Inhabited

mutual
/-- The derivation `d`, as annotated data. -/
partial def Matches.annot {S : Schema} {t : Ty} {v : CBOR} {b : Bool} (step : Option Step)
    (rules : List String) (d : Matches S t v b) : Annot :=
  let node (msg : String) (children : List Annot := []) : Annot :=
    { label := stepLabel step, step, value := v.short, rules, ty := some t.brief, children,
      status := if b then .ok else .fail msg }
  let mismatch := node s!"expected {t.brief}"
  match t, v, d with
  | .ref n _, _, .ref _ d' =>
    let a := d'.annot step (rules ++ [n])
    -- The status is this node's own outcome, which is the same as the rule's.
    { a with status := if b then .ok else a.status }
  | .ref n _, _, .refNone _ => node s!"there is no type rule {n}"
  | .param i, _, .param => node s!"generic parameter {i} has no argument"
  | _, _, .altL d' => d'.annot step rules
  | _, _, .altR d1 d2 =>
    if b then d2.annot step rules else
    -- Of the alternatives tried, show the one the data has the shape of.
    match (d1.altLeaves ++ d2.altLeaves).filter (·.2.2.shapeOk) with
    | [⟨a, _, da⟩] =>
      let inner := da.annot step rules
      { inner with ty := some t.brief, status := match inner.status with
          | .fail m => .fail s!"matches none of the choices; as {a.brief}: {m}"
          | s => s }
    | _ => mismatch
  -- A float that is the literal rounded to a narrower width, as a sender that
  -- only writes that width would send it: say why it still doesn't match.
  | .floatLit n, .float w bits, .prim _ =>
    if w != .double && (n.roundTo w).compare (w.value bits) == some .eq then
      node (s!"expected {t.brief}: this is the {w.name} nearest to it, but a literal " ++
        "stands for the nearest double, which is a different number")
    else mismatch
  | _, _, .prim _ => mismatch
  | .cborOf _ seq, .bytes _, .cbor _ _ dw =>
    node "what the bytes hold doesn't match" [dw.annot (some (.embedded seq)) []]
  | .cborOf _ seq, .bytes _, .cborDup (w := w) _ _ =>
    node "what the bytes hold is not valid CBOR: a map in it has a key twice" (dupAnnot? (some (.embedded seq)) w).toList
  | .cborOf _ seq, .bytes bs, .cborUndecodable _ =>
    node <| if seq then "the bytes don't hold a sequence of CBOR items"
      else match CBOR.decodeList bs with
        | .error e => s!"the bytes don't hold a CBOR item: {e}"
        | .ok _ => "the bytes don't hold a CBOR item"
  | _, _, .cborOther _ => mismatch
  | .bitsOf ctl, _, .bits _ db =>
    match db.firstBad? with
    | some n => node s!"bit {n} is set, but {ctl.brief} doesn't allow it"
    | none => node ""
  | _, _, .bitsOther _ => node ".bits needs a uint or a byte string"
  | _, _, .andL d1 =>
    -- The target fails: show it, as the whole type.
    { d1.annot step rules with ty := some t.brief }
  | .and _ c, _, .and _ d2 =>
    match c with
    | .sizeIn lo hi =>
      let want := if lo == hi then s!"{lo}" else s!"{lo} to {hi}"
      match v with
      | .bytes bs => node s!"expected {want} bytes, found {bs.length}"
      | .text s => node s!"expected {want} bytes of text, found {s.utf8ByteSize}"
      | .uint _ => node s!"expected a uint that fits in {hi} bytes"
      | _ => mismatch
    | _ =>
      -- The control fails: show why, as the whole type.
      let inner := d2.annot step rules
      { inner with ty := some t.brief, status := if b then .ok else inner.status }
  | _, .array xs, .array da =>
    let r := da.view 0
    let k := r.consumed
    let indexed := (xs.drop k).zipIdx k
    match r.err with
    | some e =>
      let others := (indexed.drop (r.items.length - k)).map fun (x, i) => unchecked (.item i) x
      node e (r.items ++ others)
    | none =>
      let extra := indexed.map fun (x, i) =>
        -- The first leftover item stopped a repetition: show why it didn't match it.
        match (if i == k then r.stops.find? (·.at_ == k) else none) with
        | some s => { s.item.getD (unchecked (.item i) x) with status := .fail s.msg }
        | none => { unchecked (.item i) x with status := .fail "left over: the array should end before it" }
      let msg := if extra.isEmpty then "" else s!"{plural extra.length "item"} left over, from item {k}"
      node msg (r.items ++ extra)
  | _, _, .arrayOther _ => mismatch
  | _, .map kvs, .map dm =>
    let r := dm.view kvs
    match r.err with
    | some e => node e (r.members ++ r.rest.map fun (k, v) => unchecked (.member (memberIdx kvs k) k) v)
    | none =>
      let extra := r.rest.map fun (k, v) =>
        { unchecked (.member (memberIdx kvs k) k) v with status := .fail "not allowed: no entry of the map's group picks it" }
      let msg := if extra.isEmpty then "" else s!"{plural extra.length "member"} not allowed"
      node msg (r.members ++ extra)
  | _, _, .mapOther _ => mismatch
  | _, .tag m _, .tagIn _ dw => node "the tagged item doesn't match" [dw.annot (some (.tagged m)) []]
  | .tagIn num _, .tag m _, .tagInOther _ => node s!"expected tag {num.describe}, found tag {m}"
  | _, _, .tagInNot _ => mismatch

/-- What the derivation `d` of an array group, `offset` items in, says about
the items it covers. Each item is shown with its own type, not the array's. -/
partial def ArrMatch.view {S : Schema} {g : Group} {xs : List CBOR} {o : Option (List CBOR)}
    (d : ArrMatch S g xs o) (offset : Nat) : ArrView :=
  match g, d with
  | _, .empty => {}
  | .entry occ t, .entry dr => entryView occ t t.brief dr offset
  | .kv occ k t cut, .kv dr =>
    entryView occ t ((bareKey? k cut).elim t.brief fun l => s!"{l}: {t.brief}") dr offset
  | _, .seq d1 d2 =>
    let ra := d1.view offset
    ra.append (d2.view (offset + ra.consumed))
  | _, .seqFail d1 => d1.view offset
  | _, .altL d1 => d1.view offset
  | _, .altR d1 d2 =>
    let rb := d2.view offset
    if rb.err.isNone then rb else
    -- Neither matched: show the one that got further.
    let ra := d1.view offset
    let r := if ra.items.length ≥ rb.items.length then ra else rb
    let msg := s!"none of the choices match at item {offset}; {r.err.getD ""}"
    { r with err := some msg, wanted := none }
  | .ref n _, .refNone _ => { err := some s!"there is no group rule {n}" }
  | _, .ref _ d' => d'.view offset
  | .rep occ g', .rep dg => dg.view occ g' 0 offset {}

/-- A repeated entry `occ t`, described as `what`, from its derivation. -/
partial def entryView {S : Schema} {t : Ty} {xs : List CBOR} {k : Nat} {rest : List CBOR}
    (occ : Occ) (t' : Ty) (what : String) (dr : ArrReps S t occ.hi xs k rest)
    (offset : Nat) : ArrView :=
  let (taken, stopper) := dr.items
  let items := taken.zipIdx offset |>.map fun (⟨_, dx⟩, i) => dx.annot (some (.item i)) []
  let at_ := offset + taken.length
  let stopAnnot := stopper.map fun ⟨_, dx⟩ => dx.annot (some (.item at_)) []
  -- The repetition stopped at an item that doesn't match, not at its bound.
  let stops := match stopAnnot with
    | some a =>
      let why := match a.status with
        | .fail m => if m.isEmpty || a.children.any (·.failed) then "" else s!": {m}"
        | _ => ""
      if occ.hi != some taken.length then
        [{ at_, item := some a,
           msg := s!"left over: a repetition of {t'.brief} stopped here, as this doesn't match it{why}" }]
      else []
    | none => []
  if occ.lo ≤ taken.length then { items, consumed := taken.length, stops }
  else match stopAnnot with
    | some a =>
      { items := items ++ [a], consumed := taken.length, wanted := some (at_, what),
        err := some s!"item {at_} should be {what}" }
    | none =>
      { items, consumed := taken.length,
        err := some s!"the array ends after {plural at_ "item"}, but expected {occ.lo - taken.length} more {what}" }

/-- A repeated group `occ g`, from the derivation of its repetitions: `k`
done so far, `acc` what they covered. -/
partial def ArrGReps.view {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat} {xs : List CBOR}
    {r : Option (List CBOR)} (occ : Occ) (g' : Group) (k : Nat) (offset : Nat)
    (acc : ArrView) : ArrGReps S g lo allow xs r → ArrView
  | .full => acc
  | .stop _ dg =>
    let rr := dg.view offset
    -- Enough repetitions: the attempt that failed is why the repetition stopped here.
    if occ.lo ≤ k then
      let why := match rr.wanted, rr.err with
        | some (i, what), _ => if i == offset then s!"as this should be {what}" else s!"as item {i} should be {what}"
        | none, some e => s!"as {e}"
        | none, none => "as it doesn't match from here"
      { acc with stops := acc.stops ++
          [{ at_ := offset, item := rr.items.find? (·.step == some (.item offset)),
             msg := s!"left over: a repetition of ({g'.describe}) stopped here, {why}" }] }
    else
    { items := acc.items ++ rr.items, consumed := acc.consumed + rr.consumed, stops := acc.stops,
      err := some s!"expected at least {plural occ.lo "repetition"} of ({g'.describe}), found {k}; {rr.err.getD ""}" }
  | .empty _ dg _ => acc.append (dg.view offset)
  | .step _ dg _ dnext =>
    let rr := dg.view offset
    dnext.view occ g' (k + 1) (offset + rr.consumed) (acc.append rr)

/-- What the derivation `d` of a map group says about the members, of `all`. -/
partial def MapMatch.view {S : Schema} {g : Group} {kvs : List (CBOR × CBOR)} {r : MapOut}
    (all : List (CBOR × CBOR)) (d : MapMatch S g kvs r) : MapView :=
  match g, d with
  | _, .empty => { rest := kvs }
  | .entry _ t, .entryNoKey => { rest := kvs, err := some s!"{t.brief} has no key, so it can't match a map member" }
  | .kv occ k v cut, .kv dr =>
    dr.view all occ k v ((bareKey? k cut).elim s!"{k.brief} => {v.brief}" fun l => s!"{l}: {v.brief}") [] 0
  | _, .seq d1 d2 =>
    let a := d1.view all
    let b := d2.view all
    { b with members := a.members ++ b.members }
  | _, .seqFail d1 | _, .seqCut d1 | _, .altL d1 | _, .altCut d1 => d1.view all
  | _, .altR d1 d2 =>
    let r2 := d2.view all
    if r2.err.isNone then r2 else
    -- Neither matched: show the one that got further.
    let r1 := d1.view all
    let r := if r1.members.length ≥ r2.members.length then r1 else r2
    { r with err := some s!"none of the choices match; {r.err.getD ""}" }
  | .ref n _, .refNone _ => { rest := kvs, err := some s!"there is no group rule {n}" }
  | _, .ref _ d' => d'.view all
  | .rep occ g', .rep dg => dg.view all occ g' 0 []

/-- A repeated entry `occ k => v`, described as `what`, from the derivation of
its picks among the members `all`: `picked` so far, `n` of them. -/
partial def MapReps.view {S : Schema} {k v : Ty} {cut : Bool} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : Option (Nat × List (CBOR × CBOR))}
    (all : List (CBOR × CBOR)) (occ : Occ)
    (kt vt : Ty) (what : String) (picked : List Annot) (n : Nat) (d : MapReps S k v cut allow kvs r) :
    MapView :=
  let member {ok : Bool} (m : PickedMember S v ok) : Annot :=
    { m.d.annot (some (.member (memberIdx all m.key) m.key)) [] with key := some kt.brief }
  let done : MapView :=
    if occ.lo ≤ n then { members := picked, rest := kvs }
    else { members := picked, rest := kvs, err := some s!"missing {what}" }
  match d with
  | .full => done
  | .stop _ dp =>
    if occ.lo ≤ n then done else
    -- A member whose key matches but whose value doesn't is the likely culprit.
    match dp.culprit? with
    | some m =>
      { members := picked ++ [member m], rest := kvs.eraseIdx m.idx,
        err := some s!"missing {what}: the member with key {keyText m.key} has a value that doesn't match" }
    | none => done
  | .cut _ dp =>
    match dp.cutAt? with
    | some m =>
      { members := picked ++ [member m], rest := kvs.eraseIdx m.idx,
        err := some s!"the value for key {keyText m.key} must be {vt.brief} (the key has a cut)" }
    | none => { members := picked, rest := kvs, err := some "a key with a cut has a value that doesn't match" }
  | .step _ dp dnext =>
    let picked := match dp.hit? with
      | some m => picked ++ [member m]
      | none => picked
    dnext.view all occ kt vt what picked (n + 1)

/-- A repeated map group `occ g`, from the derivation of its repetitions: `k`
done so far, `acc` the members of `all` they picked. -/
partial def MapGReps.view {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : MapOut} (all : List (CBOR × CBOR)) (occ : Occ) (g' : Group) (k : Nat)
    (acc : List Annot) : MapGReps S g lo allow kvs r → MapView
  | .full => { members := acc, rest := kvs }
  | .stop _ dg =>
    if occ.lo ≤ k then { members := acc, rest := kvs } else
    let rr := dg.view all
    let msg := s!"expected at least {plural occ.lo "repetition"} of ({g'.describe}), found {k}; {rr.err.getD ""}"
    { members := acc ++ rr.members, rest := rr.rest, err := some msg }
  | .cut _ dg => let rr := dg.view all; { rr with members := acc ++ rr.members }
  | .empty _ dg _ => let rr := dg.view all; { rr with members := acc ++ rr.members }
  | .step _ dg _ dnext => dnext.view all occ g' (k + 1) (acc ++ (dg.view all).members)

end
/-- `v`, annotated against the root of `S`. -/
def annotate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Annot :=
  -- A map with a key twice makes `v` invalid whatever it matches (ADR 0011).
  if let some a := dupAnnot? none v then a else
  match deriveRoot S v fuel with
  | some ⟨_, d⟩ => d.annot none []
  -- Out of fuel: there is no derivation to show.
  | none => { label := "$", value := v.short, ty := some S.root, status := .fail outOfFuelMsg }

/-- The annotated data when `v` isn't valid for `S`, or `none` if it is. -/
def explain (S : Schema) (v : CBOR) (fuel := defaultFuel) : Option Annot :=
  if validate S v fuel then none else some (annotate S v fuel)

/-- An explanation comes exactly with a rejection. -/
theorem explain_eq_none {S : Schema} {v : CBOR} {fuel : Nat} :
    explain S v fuel = none ↔ validate S v fuel = true := by
  unfold explain
  split <;> simp_all

/-! ## Printing -/

/-- The first failure, following the first failing child down: its path from
this part, and the reason. -/
partial def Annot.firstFailureAt (a : Annot) : Option (Path × String) :=
  match a.status with
  | .fail msg =>
    match a.children.find? (·.failed) with
    | some c => c.firstFailureAt.map fun (p, m) => (a.step.toList ++ p, m)
    | none => some (a.step.toList, if msg.isEmpty then "doesn't match" else msg)
  | _ => none

/-- The first failure of a tree for a whole value, with its path rendered. -/
def Annot.firstFailure (a : Annot) : Option (String × String) :=
  a.firstFailureAt.map fun (p, m) => (p.label, m)

def Status.mark : Status → String
  | .ok => "✓"
  | .fail _ => "✗"
  | .unchecked => "·"

/-- The tree, one part per line, children indented. -/
partial def Annot.render (a : Annot) (indent : Nat := 0) : String :=
  let pad := "".pushn ' ' indent
  let key := (a.key.map (s!"{·} => ")).getD ""
  let ty := match a.ty with
    | some ty =>
      let rules := if a.rules.isEmpty then "" else " > ".intercalate a.rules ++ " = "
      s!" : {key}{rules}{ty}"
    | none => ""
  let msg := match a.status with
    | .fail m => if m.isEmpty then "" else s!"  ← {m}"
    | _ => ""
  let line := s!"{pad}{a.status.mark} {a.label} {a.value}{ty}{msg}"
  String.join (line :: a.children.map fun c => "\n" ++ c.render (indent + 2))

/-- How many parts in a row that fail for the same reason are shown before
the rest are summarised. -/
def repeatsShown : Nat := 3

/-- Keep the parts that failed, and their ancestors. Runs of parts that
matched, or weren't checked, are summarised, and so is a long run of parts
that fail for the same reason, after the first `repeatsShown`. -/
partial def Annot.prune (a : Annot) : Annot :=
  { a with children := go a.children [] }
where
  /-- `acc` holds the result so far, in reverse. -/
  go : List Annot → List Annot → List Annot
    | [], acc => acc.reverse
    | c :: cs, acc =>
      if c.failed then
        let same := if c.children.isEmpty then cs.takeWhile (sameFailure c) else []
        -- Summarise only what would take more than one line to show.
        if same.length ≤ repeatsShown then go cs (c.prune :: acc)
        else
          let shown := c :: same.take (repeatsShown - 1)
          let n := same.length + 1 - repeatsShown
          go (cs.drop same.length)
            ({ label := "…", value := s!"{n} more", status := c.status } :: shown.reverse ++ acc)
      else
        let same := cs.takeWhile fun d => !d.failed && sameKind c d
        let n := same.length + 1
        let text := match c.status with
          | .unchecked => s!"{n} not checked"
          | _ => s!"{n} more, matching"
        go (cs.drop same.length) ({ label := "…", value := text, status := c.status } :: acc)
  sameKind (c d : Annot) : Bool :=
    match c.status, d.status with
    | .unchecked, .unchecked => true
    | .ok, .ok => true
    | _, _ => false
  /-- `d` fails, with nothing below it, for the reason `c` does. -/
  sameFailure (c d : Annot) : Bool :=
    d.children.isEmpty &&
      match c.status, d.status with
      | .fail m, .fail m' => m == m'
      | _, _ => false

/-- An annotated tree as JSON: each node's `label`, `value`, `key` (for a map
member), `rules`, `ty`, `status` (`ok`, `fail` or `unchecked`), `reason` (for
a failure) and `children`. -/
partial def Annot.toJson (a : Annot) : Json :=
  let (status, reason) := match a.status with
    | .ok => ("ok", none)
    | .fail m => ("fail", some m)
    | .unchecked => ("unchecked", none)
  Json.objOpt
    [ ("label", some (.str a.label)), ("value", some (.str a.value)),
      ("key", a.key.map .str), ("rules", some (.arr (a.rules.map .str))),
      ("ty", a.ty.map .str), ("status", some (.str status)), ("reason", reason.map .str),
      ("children", some (.arr (a.children.map Annot.toJson))) ]

end Cwtch
