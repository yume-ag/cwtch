import Cwytch.Soundness
import Cwytch.CBOR.Decode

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
blame on which repetition), as is the wording. Maps are still annotated by
walking the schema next to the validator, and so is data on which the
validator runs out of fuel, which has no derivation.

`explain S v` is the tree when `v` is invalid, and `none` otherwise;
`explain_eq_none` proves that it comes exactly with a rejection.
-/

namespace Cwytch

inductive Status where
  | ok
  | fail (msg : String)
  | unchecked
  deriving Inhabited

structure Annot where
  /-- Where this part is in its parent: `$`, `[3]`, `["fee"]`, `#6.24`, `<cbor>`. -/
  label : String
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

/-! ## Describing types and data -/

def shorten (s : String) (n : Nat := 60) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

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
  | .entry o (some l) t => s!"{o.describe}{l}: {t.describe}"
  | .entry o none t => o.describe ++ t.describe
  | .kv o k v cut =>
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

/-! ## Building the tree -/

/-- The alternatives of a type choice. -/
def Ty.alts : Ty → List Ty
  | .alt a b => a.alts ++ b.alts
  | t => [t]

/-- Whether `v` has the shape of `t` (an array for an array type, and so on),
so that the parts inside it are worth annotating against `t`. -/
partial def shapeMatches (S : Schema) (fuel : Nat) (t : Ty) (v : CBOR) : Bool :=
  match fuel, t, v with
  | 0, _, _ => false
  | fuel + 1, .ref n args, v => match S.type? n args with
    | some t => shapeMatches S fuel t v
    | none => false
  | _, .array _, .array _ => true
  | _, .map _, .map _ => true
  | _, .tagIn num _, .tag m _ => primMatch num (.uint m)
  | _, .cbor .., .bytes _ => true
  | fuel + 1, .size t _ _, v => shapeMatches S fuel t v
  | _, _, _ => false

def outOfFuelMsg : String :=
  "out of fuel: the schema nests too deeply here, or refers to itself without end"

def unchecked (label : String) (v : CBOR) : Annot := { label, value := v.short, status := .unchecked }

/-- A map key in a message. -/
def keyText (k : CBOR) : String := shorten (CBOR.toDiag k) 30

def keyLabel (k : CBOR) : String := s!"[{keyText k}]"

/-- What annotating the items an array group consumes gives. -/
structure ArrNote where
  items : List Annot
  /-- How many items the group consumed. -/
  consumed : Nat
  /-- Why the group failed, if it did. -/
  err : Option String := none
  /-- Repetitions that stopped at an item that doesn't match them: their
  type, and the item's index. A leftover item is explained by them. -/
  stops : List (Ty × Nat) := []
  deriving Inhabited

/-- How the validator's `mapReps` picks members for an entry, keeping the
members it picks: the picked members, those left, and the member that hit a
cut, if one did (which isn't among those left). -/
partial def picksFor (fk fv : CBOR → Option Bool) (cut : Bool) (allow : Option Nat)
    (kvs : List (CBOR × CBOR)) : List (CBOR × CBOR) × List (CBOR × CBOR) × Option (CBOR × CBOR) :=
  if allow = some 0 then ([], kvs, none) else
  -- One pick: the first member whose key and value match, or with a cut, whose
  -- key matches (`true` if its value doesn't: it hit the cut); and the others.
  let rec pick : List (CBOR × CBOR) → Option (Bool × (CBOR × CBOR) × List (CBOR × CBOR))
    | [] => none
    | (a, b) :: rest =>
      if fk a == some true && (cut || fv b == some true) then some (fv b != some true, (a, b), rest)
      else (pick rest).map fun (c, p, r) => (c, p, (a, b) :: r)
  match pick kvs with
  | none => ([], kvs, none)
  | some (true, p, rest) => ([], rest, some p)
  | some (false, p, rest) =>
    let (ps, r, c) := picksFor fk fv cut (Occ.dec allow) rest
    (p :: ps, r, c)

mutual
/-- Annotate `v` against `t`, with the validator's fuel. -/
partial def annotateTy (S : Schema) (fuel : Nat) (label : String) (rules : List String) (t : Ty)
    (v : CBOR) : Annot :=
  let ok := checkTy S fuel t v == some true
  let node (ty : Ty) (rules : List String) (msg : String) (children : List Annot := []) : Annot :=
    { label, value := v.short, rules, ty := some ty.brief, children,
      status := if ok then .ok else .fail msg }
  let mismatch (ty : Ty) (rules : List String) := node ty rules s!"expected {ty.brief}"
  match fuel with
  | 0 => node t rules outOfFuelMsg
  | fuel + 1 =>
    match t, v with
    | .ref n args, v =>
      match S.type? n args with
      | some t' =>
        let a := annotateTy S fuel label (rules ++ [n]) t' v
        -- The status is this node's own outcome, which is the same as the rule's.
        { a with status := if ok then .ok else a.status }
      | none => node t rules s!"there is no type rule {n}"
    | .alt .., v =>
      let alts := t.alts
      if ok then
        -- Annotate with the first alternative that matches.
        match alts.find? fun a => checkTy S (fuel + 1) a v == some true with
        | some a => annotateTy S (fuel + 1) label rules a v
        | none => node t rules ""
      else
        match alts.filter fun a => shapeMatches S (fuel + 1) a v with
        | [a] =>
          let inner := annotateTy S (fuel + 1) label rules a v
          { inner with ty := some t.brief, status := match inner.status with
              | .fail m => .fail s!"matches none of the choices; as {a.brief}: {m}"
              | s => s }
        | _ => mismatch t rules
    -- A float that is the literal rounded to a narrower width, as a sender that
    -- only writes that width would send it: say why it still doesn't match.
    | .floatLit n, .float w bits =>
      if w != .double && (n.roundTo w).compare (w.value bits) == some .eq then
        node t rules (s!"expected {t.brief}: this is the {w.name} nearest to it, but a literal " ++
          "stands for the nearest double, which is a different number")
      else mismatch t rules
    | .size t' lo hi, v =>
      if checkTy S fuel t' v == some true then
        let want := if lo == hi then s!"{lo}" else s!"{lo} to {hi}"
        match v with
        | .bytes b => node t rules s!"expected {want} bytes, found {b.length}"
        | .text s => node t rules s!"expected {want} bytes of text, found {s.utf8ByteSize}"
        | .uint _ => node t rules s!"expected a uint that fits in {hi} bytes"
        | _ => mismatch t rules
      else
        let a := annotateTy S fuel label rules t' v
        { a with ty := some t.brief }
    | .cbor base inner seq, .bytes b =>
      if checkTy S fuel base (.bytes b) == some true then
        match CBOR.decodeContent seq b with
        | some w => node t rules "what the bytes hold doesn't match" [annotateTy S fuel "<cbor>" [] inner w]
        | none =>
          let why := if seq then "the bytes don't hold a sequence of CBOR items"
            else match CBOR.decodeList b with
              | .error e => s!"the bytes don't hold a CBOR item: {e}"
              | .ok _ => "the bytes don't hold a CBOR item"
          node t rules why
      else
        let a := annotateTy S fuel label rules base (.bytes b)
        { a with ty := some t.brief }
    | .array g, .array xs =>
      let r := annotArr S fuel g xs 0
      let k := r.consumed
      let indexed := (xs.drop k).zipIdx (k : Nat)
      match r.err with
      | some e =>
        let others := (indexed.drop (r.items.length - k)).map fun (x, i) => unchecked s!"[{i}]" x
        node t rules e (r.items ++ others)
      | none =>
        let extra := indexed.map fun (x, i) =>
          -- The first leftover item stopped a repetition: show why it didn't match it.
          match (if i == k then r.stops.find? (·.2 == k) else none) with
          | some (t', _) =>
            let a := annotateTy S (fuel - 1) s!"[{i}]" [] t' x
            let why := match a.status with
              | .fail m => if m.isEmpty || a.children.any (·.failed) then "" else s!": {m}"
              | _ => ""
            { a with status := .fail s!"left over: a repetition of {t'.brief} stopped here, as this doesn't match it{why}" }
          | none => { unchecked s!"[{i}]" x with status := .fail "left over: the array should end before it" }
        let msg := if extra.isEmpty then "" else s!"{plural extra.length "item"} left over, from item {k}"
        node t rules msg (r.items ++ extra)
    | .map g, .map kvs =>
      if !CBOR.keysDistinct kvs then
        let what := match CBOR.dupKey? kvs with
          | some k => s!"the key {CBOR.toDiag k} appears more than once"
          | none => "two of its keys are equal"
        node t rules s!"{what}: a map's keys must be distinct (RFC 8949 §5.6)" []
      else
      let (members, rest, err) := annotMap S fuel g kvs
      match err with
      | some e => node t rules e (members ++ rest.map fun (k, v) => unchecked (keyLabel k) v)
      | none =>
        let extra := rest.map fun (k, v) =>
          { unchecked (keyLabel k) v with status := .fail "not allowed: no entry of the map's group picks it" }
        let msg := if extra.isEmpty then "" else s!"{plural extra.length "member"} not allowed"
        node t rules msg (members ++ extra)
    | .tagIn num t', .tag m w =>
      if primMatch num (.uint m) then
        node t rules "the tagged item doesn't match" [annotateTy S fuel s!"#6.{m}" [] t' w]
      else node t rules s!"expected tag {num.describe}, found tag {m}"
    | .bits t' ctl, v =>
      if checkTy S fuel t' v == some true then
        match setBits v with
        | some ns =>
          match ns.find? fun n => checkTy S fuel ctl (.uint n) != some true with
          | some n => node t rules s!"bit {n} is set, but {ctl.brief} doesn't allow it"
          | none => node t rules ""
        | none => node t rules ".bits needs a uint or a byte string"
      else
        let a := annotateTy S fuel label rules t' v
        { a with ty := some t.brief }
    | .and a b, v =>
      -- The side that failed.
      let a' := if checkTy S fuel a v == some true then b else a
      let inner := annotateTy S fuel label rules a' v
      { inner with ty := some t.brief, status := if ok then .ok else inner.status }
    | .param i, _ => node t rules s!"generic parameter {i} has no argument"
    | t, _ => mismatch t rules

/-- Annotate the items of an array that `g` consumes, `offset` items in. Each
item is annotated with its own type's rules, not the array's. -/
partial def annotArr (S : Schema) (fuel : Nat) (g : Group) (xs : List CBOR) (offset : Nat) : ArrNote :=
  match fuel with
  | 0 => { items := [], consumed := 0, err := some outOfFuelMsg }
  | fuel + 1 =>
    let entry (o : Occ) (what : String) (t : Ty) : ArrNote :=
      match arrReps (checkTy S fuel t) o.hi xs with
      | some (k, rest) =>
        let items := (xs.take k).zipIdx offset |>.map fun (x, i) => annotateTy S fuel s!"[{i}]" [] t x
        -- The repetition stopped at an item that doesn't match, not at its bound.
        let stops := if !rest.isEmpty && o.hi != some k then [(t, offset + k)] else []
        if o.lo ≤ k then { items, consumed := k, stops }
        else match rest with
          | x :: _ =>
            { items := items ++ [annotateTy S fuel s!"[{offset + k}]" [] t x], consumed := k,
              err := some s!"item {offset + k} should be {what}" }
          | [] =>
            { items, consumed := k,
              err := some s!"the array ends after {plural (offset + k) "item"}, but expected {o.lo - k} more {what}" }
      | none => { items := [], consumed := 0, err := some outOfFuelMsg }
    match g with
    | .empty => { items := [], consumed := 0 }
    | .entry o (some l) t => entry o s!"{l}: {t.brief}" t
    | .entry o none t => entry o t.brief t
    | .kv o _ t _ => entry o t.brief t
    | .seq a b =>
      let ra := annotArr S fuel a xs offset
      if ra.err.isSome then ra else
      let rb := annotArr S fuel b (xs.drop ra.consumed) (offset + ra.consumed)
      { items := ra.items ++ rb.items, consumed := ra.consumed + rb.consumed, err := rb.err,
        stops := ra.stops ++ rb.stops }
    | .alt a b =>
      let ra := annotArr S fuel a xs offset
      if ra.err.isNone then ra else
      let rb := annotArr S fuel b xs offset
      if rb.err.isNone then rb else
      -- Neither matched: show the one that got further.
      let r := if ra.items.length ≥ rb.items.length then ra else rb
      { r with err := some s!"none of the choices match at item {offset}; {r.err.getD ""}" }
    | .ref n args =>
      match S.group? n args with
      | some g' => annotArr S fuel g' xs offset
      | none => { items := [], consumed := 0, err := some s!"there is no group rule {n}" }
    | .rep o g =>
      -- Apply `g` again and again, as the validator does.
      let rec go (k : Nat) (allow : Option Nat) (xs : List CBOR) (off : Nat) (acc : ArrNote) : ArrNote :=
        if allow = some 0 then acc else
        let r := annotArr S fuel g xs off
        match r.err with
        | some e =>
          if o.lo ≤ k then acc
          else
            let msg := s!"expected at least {plural o.lo "repetition"} of ({g.describe}), found {k}; {e}"
            { acc with items := acc.items ++ r.items, consumed := acc.consumed + r.consumed, err := some msg }
        | none =>
          let acc : ArrNote :=
            { acc with items := acc.items ++ r.items, consumed := acc.consumed + r.consumed, stops := acc.stops ++ r.stops }
          if r.consumed == 0 then acc
          else go (k + 1) (Occ.dec allow) (xs.drop r.consumed) (off + r.consumed) acc
      go 0 o.hi xs offset { items := [], consumed := 0 }

/-- Annotate the members of a map that `g` picks. Gives the annotations,
the members left, and why `g` failed, if it did. -/
partial def annotMap (S : Schema) (fuel : Nat) (g : Group)
    (kvs : List (CBOR × CBOR)) : List Annot × List (CBOR × CBOR) × Option String :=
  match fuel with
  | 0 => ([], kvs, some outOfFuelMsg)
  | fuel + 1 =>
    let member (k v : Ty) (p : CBOR × CBOR) : Annot :=
      { annotateTy S fuel (keyLabel p.1) [] v p.2 with key := some k.brief }
    let entry (o : Occ) (k v : Ty) (cut : Bool) (what : String) :
        List Annot × List (CBOR × CBOR) × Option String :=
      let (picked, rest, cutAt) := picksFor (checkTy S fuel k) (checkTy S fuel v) cut o.hi kvs
      let ms := picked.map (member k v)
      match cutAt with
      | some p =>
        (ms ++ [member k v p], rest,
          some s!"the value for key {keyText p.1} must be {v.brief} (the key has a cut)")
      | none =>
        if o.lo ≤ picked.length then (ms, rest, none) else
        -- A member whose key matches but whose value doesn't is the likely culprit.
        match rest.findIdx? fun (a, b) => checkTy S fuel k a == some true && checkTy S fuel v b != some true with
        | some i =>
          let p := rest[i]!
          (ms ++ [member k v p], rest.eraseIdx i,
            some s!"missing {what}: the member with key {keyText p.1} has a value that doesn't match")
        | none => (ms, rest, some s!"missing {what}")
    match g with
    | .empty => ([], kvs, none)
    | .entry o (some l) t => entry o (.textLit l) t true s!"{l}: {t.brief}"
    | .entry _ none t => ([], kvs, some s!"{t.brief} has no key, so it can't match a map member")
    | .kv o k v cut => entry o k v cut s!"{k.brief} => {v.brief}"
    | .seq a b =>
      let (aa, ra, ea) := annotMap S fuel a kvs
      if ea.isSome then (aa, ra, ea) else
      let (bb, rb, eb) := annotMap S fuel b ra
      (aa ++ bb, rb, eb)
    | .alt a b =>
      let r1 := annotMap S fuel a kvs
      match mapG S fuel a kvs with
      | some (.ok _) | some .cut => r1
      | _ =>
        let r2 := annotMap S fuel b kvs
        if r2.2.2.isNone then r2 else
        let (ms, rest, e) := if r1.1.length ≥ r2.1.length then r1 else r2
        (ms, rest, some s!"none of the choices match; {e.getD ""}")
    | .ref n args =>
      match S.group? n args with
      | some g' => annotMap S fuel g' kvs
      | none => ([], kvs, some s!"there is no group rule {n}")
    | .rep o g =>
      let rec go (k : Nat) (allow : Option Nat) (kvs : List (CBOR × CBOR)) (acc : List Annot) :
          List Annot × List (CBOR × CBOR) × Option String :=
        if allow = some 0 then (acc, kvs, none) else
        let (ms, rest, err) := annotMap S fuel g kvs
        match err, mapG S fuel g kvs with
        | some e, some .cut => (acc ++ ms, rest, some e)
        | some e, _ =>
          if o.lo ≤ k then (acc, kvs, none)
          else (acc ++ ms, rest, some s!"expected at least {plural o.lo "repetition"} of ({g.describe}), found {k}; {e}")
        | none, _ =>
          if rest.length < kvs.length then go (k + 1) (Occ.dec allow) rest (acc ++ ms)
          else (acc ++ ms, rest, none)
      go 0 o.hi kvs []
end

/-! ## Rendering derivations

An explanation is the derivation of the validator's outcome (`deriveRoot`),
rendered: what each part was matched against, which entry consumed which
items, and where a repetition stopped are all read from it (ADR 0009). What
is *highlighted* is chosen on top of it: which failing alternative to show,
which leftover item to blame on which repetition, the note about narrower
floats. Maps are still annotated by walking the schema (`annotateTy`). -/

/-- The alternatives a choice tried, flattened, each with its derivation. -/
partial def Matches.altLeaves {S : Schema} {t : Ty} {v : CBOR} {b : Bool} :
    Matches S t v b → List ((t' : Ty) × (b' : Bool) × Matches S t' v b')
  | .altR d1 d2 => d1.altLeaves ++ d2.altLeaves
  | d => [⟨_, _, d⟩]

/-- Whether matching got past the shape of the data (an array for an array
type, and so on), so that the parts inside it are worth showing. -/
partial def Matches.shapeOk {S : Schema} {t : Ty} {v : CBOR} {b : Bool} : Matches S t v b → Bool
  | .ref _ d => d.shapeOk
  | .array _ | .map .. | .mapDup _ | .tagIn .. | .cbor .. | .cborUndecodable _ => true
  | .andL d => d.shapeOk
  | .and d1 d2 => d1.shapeOk || d2.shapeOk
  | _ => false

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

/-- What an array group's derivation says about the items it covers. -/
structure ArrView where
  items : List Annot := []
  /-- How many items the group consumed. -/
  consumed : Nat := 0
  /-- Why the group failed, if it did. -/
  err : Option String := none
  /-- Repetitions that stopped at an item that doesn't match them: their
  type, the item's index, and the item against the type. -/
  stops : List (Ty × Nat × Annot) := []
  deriving Inhabited

def ArrView.append (a b : ArrView) : ArrView :=
  { items := a.items ++ b.items, consumed := a.consumed + b.consumed, err := b.err,
    stops := a.stops ++ b.stops }

mutual
/-- The derivation `d`, as annotated data. `fuel` is only for map nodes, which
are still annotated by walking the schema. -/
partial def Matches.annot {S : Schema} {t : Ty} {v : CBOR} {b : Bool} (fuel : Nat) (label : String)
    (rules : List String) (d : Matches S t v b) : Annot :=
  let node (msg : String) (children : List Annot := []) : Annot :=
    { label, value := v.short, rules, ty := some t.brief, children,
      status := if b then .ok else .fail msg }
  let mismatch := node s!"expected {t.brief}"
  match t, v, d with
  | .ref n _, _, .ref _ d' =>
    let a := d'.annot fuel label (rules ++ [n])
    -- The status is this node's own outcome, which is the same as the rule's.
    { a with status := if b then .ok else a.status }
  | .ref n _, _, .refNone _ => node s!"there is no type rule {n}"
  | .param i, _, .param => node s!"generic parameter {i} has no argument"
  | _, _, .altL d' => d'.annot fuel label rules
  | _, _, .altR d1 d2 =>
    if b then d2.annot fuel label rules else
    -- Of the alternatives tried, show the one the data has the shape of.
    match (d1.altLeaves ++ d2.altLeaves).filter (·.2.2.shapeOk) with
    | [⟨a, _, da⟩] =>
      let inner := da.annot fuel label rules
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
  | _, .bytes _, .cbor _ dw => node "what the bytes hold doesn't match" [dw.annot fuel "<cbor>" []]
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
    { d1.annot fuel label rules with ty := some t.brief }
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
      let inner := d2.annot fuel label rules
      { inner with ty := some t.brief, status := if b then .ok else inner.status }
  | _, .array xs, .array da =>
    let r := da.view fuel 0
    let k := r.consumed
    let indexed := (xs.drop k).zipIdx k
    match r.err with
    | some e =>
      let others := (indexed.drop (r.items.length - k)).map fun (x, i) => unchecked s!"[{i}]" x
      node e (r.items ++ others)
    | none =>
      let extra := indexed.map fun (x, i) =>
        -- The first leftover item stopped a repetition: show why it didn't match it.
        match (if i == k then r.stops.find? (·.2.1 == k) else none) with
        | some (t', _, a) =>
          let why := match a.status with
            | .fail m => if m.isEmpty || a.children.any (·.failed) then "" else s!": {m}"
            | _ => ""
          { a with status := .fail s!"left over: a repetition of {t'.brief} stopped here, as this doesn't match it{why}" }
        | none => { unchecked s!"[{i}]" x with status := .fail "left over: the array should end before it" }
      let msg := if extra.isEmpty then "" else s!"{plural extra.length "item"} left over, from item {k}"
      node msg (r.items ++ extra)
  | _, _, .arrayOther _ => mismatch
  | _, .map kvs, .mapDup _ =>
    let what := match CBOR.dupKey? kvs with
      | some k => s!"the key {CBOR.toDiag k} appears more than once"
      | none => "two of its keys are equal"
    node s!"{what}: a map's keys must be distinct (RFC 8949 §5.6)"
  | _, _, .map .. | _, _, .mapOther _ => annotateTy S fuel label rules t v
  | _, .tag m _, .tagIn _ dw => node "the tagged item doesn't match" [dw.annot fuel s!"#6.{m}" []]
  | .tagIn num _, .tag m _, .tagInOther _ => node s!"expected tag {num.describe}, found tag {m}"
  | _, _, .tagInNot _ => mismatch

/-- What the derivation `d` of an array group, `offset` items in, says about
the items it covers. Each item is shown with its own type, not the array's. -/
partial def ArrMatch.view {S : Schema} {g : Group} {xs : List CBOR} {o : Option (List CBOR)}
    (fuel : Nat) (d : ArrMatch S g xs o) (offset : Nat) : ArrView :=
  match g, d with
  | _, .empty => {}
  | .entry occ (some l) t, .entry dr => entryView fuel occ t s!"{l}: {t.brief}" dr offset
  | .entry occ none t, .entry dr => entryView fuel occ t t.brief dr offset
  | .kv occ _ t _, .kv dr => entryView fuel occ t t.brief dr offset
  | _, .seq d1 d2 =>
    let ra := d1.view fuel offset
    ra.append (d2.view fuel (offset + ra.consumed))
  | _, .seqFail d1 => d1.view fuel offset
  | _, .altL d1 => d1.view fuel offset
  | _, .altR d1 d2 =>
    let rb := d2.view fuel offset
    if rb.err.isNone then rb else
    -- Neither matched: show the one that got further.
    let ra := d1.view fuel offset
    let r := if ra.items.length ≥ rb.items.length then ra else rb
    { r with err := some s!"none of the choices match at item {offset}; {r.err.getD ""}" }
  | .ref n _, .refNone _ => { err := some s!"there is no group rule {n}" }
  | _, .ref _ d' => d'.view fuel offset
  | .rep occ g', .rep dg => dg.view fuel occ g' 0 offset {}

/-- A repeated entry `occ t`, described as `what`, from its derivation. -/
partial def entryView {S : Schema} {t : Ty} {xs : List CBOR} {k : Nat} {rest : List CBOR}
    (fuel : Nat) (occ : Occ) (t' : Ty) (what : String) (dr : ArrReps S t occ.hi xs k rest)
    (offset : Nat) : ArrView :=
  let (taken, stopper) := dr.items
  let items := taken.zipIdx offset |>.map fun (⟨_, dx⟩, i) => dx.annot fuel s!"[{i}]" []
  let at_ := offset + taken.length
  let stopAnnot := stopper.map fun ⟨_, dx⟩ => dx.annot fuel s!"[{at_}]" []
  -- The repetition stopped at an item that doesn't match, not at its bound.
  let stops := match stopAnnot with
    | some a => if occ.hi != some taken.length then [(t', at_, a)] else []
    | none => []
  if occ.lo ≤ taken.length then { items, consumed := taken.length, stops }
  else match stopAnnot with
    | some a => { items := items ++ [a], consumed := taken.length, err := some s!"item {at_} should be {what}" }
    | none =>
      { items, consumed := taken.length,
        err := some s!"the array ends after {plural at_ "item"}, but expected {occ.lo - taken.length} more {what}" }

/-- A repeated group `occ g`, from the derivation of its repetitions: `k`
done so far, `acc` what they covered. -/
partial def ArrGReps.view {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat} {xs : List CBOR}
    {r : Option (List CBOR)} (fuel : Nat) (occ : Occ) (g' : Group) (k : Nat) (offset : Nat)
    (acc : ArrView) : ArrGReps S g lo allow xs r → ArrView
  | .full => acc
  | .stop _ dg =>
    if occ.lo ≤ k then acc else
    let rr := dg.view fuel offset
    { items := acc.items ++ rr.items, consumed := acc.consumed + rr.consumed, stops := acc.stops,
      err := some s!"expected at least {plural occ.lo "repetition"} of ({g'.describe}), found {k}; {rr.err.getD ""}" }
  | .empty _ dg _ => acc.append (dg.view fuel offset)
  | .step _ dg _ dnext =>
    let rr := dg.view fuel offset
    dnext.view fuel occ g' (k + 1) (offset + rr.consumed) (acc.append rr)
end
/-- `v`, annotated against the root of `S`. -/
def annotate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Annot :=
  match deriveRoot S v fuel with
  | some ⟨_, d⟩ => d.annot fuel "$" []
  -- Out of fuel: there is no derivation; walk the schema to show where.
  | none => annotateTy S fuel "$" [] (.ref S.root []) v

/-- The annotated data when `v` isn't valid for `S`, or `none` if it is. -/
def explain (S : Schema) (v : CBOR) (fuel := defaultFuel) : Option Annot :=
  if validate S v fuel then none else some (annotate S v fuel)

/-- An explanation comes exactly with a rejection. -/
theorem explain_eq_none {S : Schema} {v : CBOR} {fuel : Nat} :
    explain S v fuel = none ↔ validate S v fuel = true := by
  unfold explain
  split <;> simp_all

/-! ## Printing -/

/-- The first failure, following the first failing child down: the labels on
the way, and the reason. -/
partial def Annot.firstFailure (a : Annot) : Option (String × String) :=
  match a.status with
  | .fail msg =>
    match a.children.find? (·.failed) with
    | some c => (c.firstFailure).map fun (p, m) => (a.label ++ p, m)
    | none => some (a.label, if msg.isEmpty then "doesn't match" else msg)
  | _ => none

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

/-- Keep the parts that failed, and their ancestors; runs of parts that
matched, or weren't checked, are summarised. -/
partial def Annot.prune (a : Annot) : Annot :=
  { a with children := go a.children [] }
where
  /-- `acc` holds the result so far, in reverse. -/
  go : List Annot → List Annot → List Annot
    | [], acc => acc.reverse
    | c :: cs, acc =>
      if c.failed then go cs (c.prune :: acc)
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

end Cwytch
