import Std.Data.HashMap
import Cwtch.Ast
import Cwtch.Surface
import Cwtch.Resolve.Extern

/-!
# From CDDL as written to the core

Lowers the syntax tree of `Cwtch.Surface` to the core fragment of
`Cwtch.Ast`:

* rules extended with `/=` and `//=` (sockets, for instance) are merged
  into one rule, as a choice;
* each rule is classified as a type or a group. `name = (a, b)` is a group,
  and `name = other` is whatever `other` is;
* names are resolved: to a rule, a generic parameter or the prelude
  (RFC 8610 Appendix D), whose definitions are inlined. A name used with the
  wrong number of arguments, or a group used as a type, is an error;
* range bounds that name integer rules are replaced by their values.

Each rule is lowered on its own, so a problem in one rule doesn't stop the
others. Problems are either errors in the schema or valid CDDL that the core
can't express yet (`Diag.unsupported`). A schema can still be built from any
rule whose dependencies are all fine (`Resolved.schema`).

The meaning given to CDDL here is the one of `Cwtch.Semantics`. Cuts are
kept (`^ =>`, and `:` keys); `.default` is dropped, since it doesn't change
which values match.
-/

namespace Cwtch.Resolve
open Surface

/-- A problem found while resolving. -/
structure Diag where
  pos : Pos
  msg : String
  /-- Valid CDDL that the core fragment can't express yet. -/
  unsupported : Bool := false
  deriving Repr, Inhabited

instance : ToString Diag where
  toString d := s!"{d.pos}: {if d.unsupported then "not supported yet" else "error"}: {d.msg}"

/-- A rule with all its definitions (`=`, `/=` and `//=`) gathered. -/
structure Info where
  name : String
  pos : Pos
  params : List String
  /-- The definition with `=` first, if there is one, then the extensions. -/
  bodies : List Body
  /-- The kind its definitions require, if any: a group body or `//=` makes a
  group, `/=` makes a type. -/
  explicit : Option Kind := none
  /-- Whether it has a definition with `=`. -/
  hasBase : Bool := false
  deriving Inhabited

/-- The result of resolving a file. -/
structure Resolved where
  /-- Rule names, in the order they first appear. -/
  order : Array String
  infos : Std.HashMap String Info
  kinds : Std.HashMap String Kind
  /-- Each rule in the core, with the rules it refers to, or the first
  problem found in it. -/
  rules : Std.HashMap String (Except Diag (Cwtch.Rule × Array String))
  /-- Problems with the definitions themselves, such as a rule defined twice. -/
  diags : Array Diag
  /-- The external rules, by the name they are referred to with. Rules
  refer to them by that name too (in the deps of `rules`). -/
  extern : Std.HashMap String Extern := {}
  /-- The values of the external integer rules, as in `Ctx`. -/
  externInts : Std.HashMap String Int := {}
  /-- The value of each rule found to be an integer or not while resolving. -/
  ints : Std.HashMap String (Option Int) := {}

/-- The values of the external integer rules, by the name the core refers to
them with. -/
def externIntsOf (extern : Std.HashMap String Extern) : Std.HashMap String Int :=
  extern.fold (init := {}) fun m _ e => match e.int? with
    | some i => if m.contains e.cddlName then m else m.insert e.cddlName i
    | none => m

/-! ## Gathering definitions -/

def gather (rules : List Surface.Rule) : Array String × Std.HashMap String Info × Array Diag :=
  Id.run do
  let mut order : Array String := #[]
  let mut infos : Std.HashMap String Info := {}
  let mut diags : Array Diag := #[]
  for r in rules do
    let n := r.name.str
    let need : Option Kind := match r.assign, r.body with
      | .typeAlt, _ => some .type
      | .groupAlt, _ => some .group
      | .eq, .group _ => some .group
      | .eq, .type _ => none
    let params := r.params.map (·.str)
    match infos[n]? with
    | none =>
      order := order.push n
      infos := infos.insert n
        { name := n, pos := r.name.pos, params, bodies := [r.body], explicit := need,
          hasBase := r.assign == .eq }
    | some i =>
      if r.assign == .eq && i.hasBase then
        -- RFC 8610 Appendix C: "it is an error if the name was already defined
        -- with a different expression". The same expression again is fine.
        -- The same parameters and body, whatever the layout and comments.
        let same := i.params == params && i.bodies.head?.map (·.erase) == some r.body.erase
        unless same do
          diags := diags.push { pos := r.name.pos, msg := s!"{n} is defined twice (first at {i.pos.atLine})" }
        continue
      if r.assign == .eq then
        -- After `/=` or `//=`, the name is already defined: the extension made
        -- the first entry of its choice (RFC 8610 Appendix C).
        diags := diags.push { pos := r.name.pos, msg := s!"{n} is defined with = here, but already extended at {i.pos.atLine}; the definition with = must come first" }
        continue
      if r.assign != .eq && !r.params.isEmpty then
        let op := if r.assign == .typeAlt then "/=" else "//="
        diags := diags.push { pos := r.name.pos, msg := s!"{n}: generic parameters go on the definition with =, not on {op}" }
        continue
      let explicit ← match i.explicit, need with
        | some k, some k' =>
          if k != k' then
            diags := diags.push { pos := r.name.pos, msg := s!"{n} is defined as a {k} at {i.pos.atLine}, but extended here as a {k'}" }
            continue
          pure (some k)
        | k, k' => pure (k <|> k')
      let i := if r.assign == .eq then
          { i with bodies := r.body :: i.bodies, hasBase := true, params, pos := r.name.pos }
        else { i with bodies := i.bodies ++ [r.body] }
      infos := infos.insert n { i with explicit }
  return (order, infos, diags)

/-! ## The prelude (RFC 8610 Appendix D) -/

/-- Prelude names that are core types. -/
def primitive : String → Option Ty
  | "any" => some .any
  | "uint" => some .uint
  | "nint" => some .nint
  | "int" => some (.alt .uint .nint)
  | "tstr" | "text" => some .tstr
  | "bstr" | "bytes" => some .bstr
  | "bool" => some .bool
  | "true" => some (.boolLit true)
  | "false" => some (.boolLit false)
  | "null" | "nil" => some .null
  | "undefined" => some .undefined
  | _ => none

/-- The rest of the prelude, with each definition inlined. -/
def prelude (n : String) : Option Ty :=
  let biguint := Ty.tag 2 .bstr
  let bignint := Ty.tag 3 .bstr
  let int := Ty.alt .uint .nint
  let integer := Ty.alt int (.alt biguint bignint)
  let float := Ty.alt (.floatW .half) (.alt (.floatW .single) (.floatW .double))
  let pair (a b : String) := Ty.array (.seq (.kv .one (.textLit a) int true) (.kv .one (.textLit b) integer true))
  match n with
  | "tdate" => some (.tag 0 .tstr)
  | "biguint" => some biguint
  | "bignint" => some bignint
  | "bigint" => some (.alt biguint bignint)
  | "integer" => some integer
  | "unsigned" => some (.alt .uint biguint)
  | "decfrac" => some (.tag 4 (pair "e10" "m"))
  | "bigfloat" => some (.tag 5 (pair "e2" "m"))
  | "eb64url" => some (.tag 21 .any)
  | "eb64legacy" => some (.tag 22 .any)
  | "eb16" => some (.tag 23 .any)
  | "encoded-cbor" => some (.tag 24 .bstr)
  | "uri" => some (.tag 32 .tstr)
  | "b64url" => some (.tag 33 .tstr)
  | "b64legacy" => some (.tag 34 .tstr)
  | "regexp" => some (.tag 35 .tstr)
  | "mime-message" => some (.tag 36 .tstr)
  | "cbor-any" => some (.tag 55799 .any)
  -- Floats: the values a float of that width can hold (`#7.25`, `#7.26`,
  -- `#7.27`), however they are encoded (RFC 8610 §2.2.3).
  | "float16" => some (.floatW .half)
  | "float32" => some (.floatW .single)
  | "float64" => some (.floatW .double)
  | "float16-32" => some (.alt (.floatW .half) (.floatW .single))
  | "float32-64" => some (.alt (.floatW .single) (.floatW .double))
  | "float" => some float
  | "number" => some (.alt int float)
  | "time" => some (.tag 1 (.alt int float))
  | _ => none


/-- A type without the parentheses around it, if it is only that. -/
partial def unparen : Type0 → Type0
  | .choice [.plain (.paren t)] => unparen t
  | t => t

/-- Whether `t` is a tag, seen through parentheses, rules that are just another
name, and instances of generic rules, with `env` the generic parameters in
scope and what they stand for. This is what `~t` needs to know (RFC 8610 §3.7:
`~` exposes the group of an array or a map, and the type of a tag). `fuel`
bounds the chain.

Only `kinds` uses this, since a rule's kind is needed before it can be
lowered. Lowering `~n` itself looks at what `n` lowers to (`unwrapped`); this
reads the same shapes from the syntax, so that the two agree. -/
def isTag (infos : Std.HashMap String Info) : Nat → List (String × Type0) → Type0 → Bool
  | 0, _, _ => false
  | fuel + 1, env, t =>
    match unparen t with
    | .choice [.plain (.tag ..)] | .choice [.plain (.tagOf ..)] => true
    | .choice [.plain (.ref m args)] =>
      match env.lookup m.str with
      | some a => args.isEmpty && isTag infos fuel [] a
      | none =>
        match infos[m.str]? with
        | some { bodies := [.type b], params, .. } =>
          params.length == args.length && isTag infos fuel (params.zip (args.map (arg env))) b
        | some _ => false
        | none => args.isEmpty && (prelude m.str matches some (.tag ..))
    | _ => false
where
  /-- A generic argument, as what it stands for if it is a parameter in scope.
  Only the outer shape of a value in `env` matters, so the parameters deeper
  inside it needn't be replaced. -/
  arg (env : List (String × Type0)) (a : Type1) : Type0 :=
    match unparen (.choice [a]) with
    | .choice [.plain (.ref p [])] => (env.lookup p.str).getD (.choice [a])
    | t => t

/-- Whether each rule is a type or a group. A rule that is just another
name is whatever that name is. -/
def kinds (infos : Std.HashMap String Info) (extern : Std.HashMap String Extern := {}) :
    Std.HashMap String Kind := Id.run do
  let mut out : Std.HashMap String Kind := {}
  for (n, _) in infos do
    -- Follow the chain of names from `n` until a kind is known, then give
    -- it to every rule on the way. A chain that comes back to a rule on it
    -- is a type.
    let mut path : Array String := #[]
    let mut onPath : Std.HashSet String := {}
    let mut cur := n
    let mut k := Kind.type
    repeat
      if let some k' := out[cur]? then k := k'; break
      if onPath.contains cur then k := .type; break
      match step cur with
      | .inl k' =>
        if infos.contains cur then path := path.push cur
        k := k'; break
      | .inr m =>
        path := path.push cur
        onPath := onPath.insert cur
        cur := m
    for p in path do out := out.insert p k
  return out
where
  /-- The kind of rule `n`, or the name whose kind it is. -/
  step (n : String) : Kind ⊕ String :=
    match infos[n]? with
    | none => .inl ((extern[n]?.map (·.kind)).getD .type)
    | some i =>
      match i.explicit, i.bodies with
      | some k, _ => .inl k
      | none, [.type t] =>
        -- `~x` is a group, or a type if `x` is a tag.
        if let .choice [.plain (.unwrap m args)] := t then
          .inl (if isTag infos (infos.size + 1) [] (.choice [.plain (.ref m args)]) then .type
            else .group) else
        match t.asRef? with
        | some (m, _) => if i.params.contains m.str then .inl .type else .inr m.str
        | none => .inl .type
      | none, _ => .inl .type

/-! ## Lowering -/

mutual
/-- The one data item `t` matches, if it matches exactly one, as `.eq` compares
them: a literal, or an array, map or tag of literals. -/
partial def _root_.Cwtch.Ty.singleton? : Ty → Option CBOR
  | .intLit i => some (CBOR.ofInt i)
  | .textLit s => some (.text s)
  | .bytesLit b => some (.bytes b)
  | .boolLit b => some (.bool b)
  | .null => some .null
  | .undefined => some .undefined
  | .floatLit n => some (.float .double n.toDoubleBits)
  | .eqVal c => some c
  | .tag n t => (CBOR.tag n) <$> t.singleton?
  | .array g => CBOR.array <$> g.arrayItems?
  | .map g => CBOR.map <$> g.mapItems?
  | _ => none

/-- The items of an array group of single values, each occurring once. -/
partial def _root_.Cwtch.Group.arrayItems? : Group → Option (List CBOR)
  | .empty => some []
  | .entry ⟨1, some 1⟩ t | .kv ⟨1, some 1⟩ _ t _ => ([·]) <$> t.singleton?
  | .seq a b => (· ++ ·) <$> a.arrayItems? <*> b.arrayItems?
  | _ => none

/-- The members of a map group of single keys and values, each occurring once. -/
partial def _root_.Cwtch.Group.mapItems? : Group → Option (List (CBOR × CBOR))
  | .empty => some []
  | .kv ⟨1, some 1⟩ k v _ => (fun a b => [(a, b)]) <$> k.singleton? <*> v.singleton?
  | .seq a b => (· ++ ·) <$> a.mapItems? <*> b.mapItems?
  | _ => none
end

/-- The kinds of data item: the major types of RFC 8949, with floats apart from
the other simple values. -/
inductive DataKind where
  | uint | nint | bytes | text | array | map | tag | simple | float
  deriving DecidableEq, Inhabited

def DataKind.all : List DataKind := [.uint, .nint, .bytes, .text, .array, .map, .tag, .simple, .float]

/-- The numbers: what `.lt` and the other ordering controls are defined for. -/
def DataKind.numbers : List DataKind := [.uint, .nint, .float]

def DataKind.of : CBOR → DataKind
  | .uint _ => .uint | .nint _ => .nint | .bytes _ => .bytes | .text _ => .text
  | .array _ => .array | .map _ => .map | .tag .. => .tag | .float .. => .float
  | .bool _ | .null | .undefined | .simple _ => .simple

/-- The kinds of data item `t` may match. It may say more than `t` matches, but
never less: a rule or a parameter isn't looked into, so it may be anything
(ADR 0006). -/
def _root_.Cwtch.Ty.kinds : Ty → List DataKind
  | .any | .ref .. | .param _ | .neVal _ => DataKind.all
  | .nothing _ => []
  | .uint => [.uint]
  | .nint => [.nint]
  | .tstr | .textLit _ | .regexp .. => [.text]
  | .bstr | .bytesLit _ | .cborOf .. => [.bytes]
  | .bool | .boolLit _ | .null | .undefined | .simpleIn .. => [.simple]
  | .intLit i => if i < 0 then [.nint] else [.uint]
  | .range lo hi => (if lo < 0 then [.nint] else []) ++ (if 0 ≤ hi then [.uint] else [])
  | .rangeOf .. => [.uint, .nint]
  | .floatW _ | .floatLit _ | .rangeF .. => [.float]
  | .cmp .. => DataKind.numbers
  -- A number equals numbers of every kind (RFC 8610 §3.8.6).
  | .eqVal c => if c.numValue?.isSome then DataKind.numbers else [DataKind.of c]
  | .sizeIn .. => [.uint, .bytes, .text]
  | .bitsOf _ => [.uint, .bytes]
  | .array _ => [.array]
  | .map _ => [.map]
  | .tagIn .. => [.tag]
  | .alt a b => a.kinds ++ b.kinds
  | .and a b => a.kinds.filter b.kinds.contains


structure Ctx where
  infos : Std.HashMap String Info
  kinds : Std.HashMap String Kind
  extern : Std.HashMap String Extern := {}
  /-- The values of the external integer rules, by the name the core refers
  to them with (`Extern.cddlName`). -/
  externInts : Std.HashMap String Int := {}
  /-- Parameters of the rule being lowered. -/
  params : List String
  /-- Where the rule being lowered is, for problems without a position of
  their own. -/
  rulePos : Pos
  /-- Rules whose groups are being spliced in (by `~` or `&`), to catch a rule
  that splices itself. -/
  splicing : List String := []
  /-- Parameters bound to groups, when a generic rule is used with group
  arguments (and so is inlined). -/
  groupParams : List (String × Group) := []

/-- The state of lowering. -/
structure St where
  /-- The names of the rules referred to so far, in order. -/
  deps : Array String := #[]
  /-- The same names, as a set. -/
  depSet : Std.HashSet String := {}
  /-- The value of each rule `intValue?` has looked at, if it is an integer.
  It doesn't depend on the rule being lowered, so it is kept from one rule to
  the next. -/
  ints : Std.HashMap String (Option Int) := {}
  /-- The rules `intValue?` is looking at, to stop at a cycle. -/
  probing : Std.HashSet String := {}

abbrev M := ReaderT Ctx (StateT St (Except Diag))

/-- The type arguments, by position (a group argument's place is never used). -/
def tyArgs (args : List (Ty ⊕ Group)) : List Ty :=
  args.map fun | .inl t => t | .inr _ => .any

/-- The context for lowering the body of rule `i`, from rule `n`, with its
parameters bound to `args`. -/
def bind (i : Info) (args : List (Ty ⊕ Group)) (n : String) (c : Ctx) : Ctx :=
  let groupParams := (i.params.zip args).filterMap fun
    | (p, .inr g) => some (p, g)
    | _ => none
  { c with params := i.params, rulePos := i.pos, splicing := n :: c.splicing, groupParams }

def err {α : Type} (pos : Pos) (msg : String) : M α := throw { pos, msg }
def unsupported {α : Type} (pos : Pos) (msg : String) : M α := throw { pos, msg, unsupported := true }

/-- Check that rule `n`, which takes `arity` arguments, is given `nargs`. -/
def checkArity (pos : Pos) (n : String) (arity nargs : Nat) : M Unit := do
  unless arity == nargs do
    if arity == 0 then err pos s!"{n} is not generic, but is given {nargs} argument(s)"
    else err pos s!"{n} takes {arity} argument(s), but is given {nargs}"

/-- Rule `n` of these files, used with `nargs` arguments somewhere it is
spliced in (`~n`, `&n`, or with group arguments): `inOther` is what can't be
done if it is in another block, `inItself` the error for using it inside
itself. -/
def ruleInfo (n : String) (pos : Pos) (nargs : Nat) (inOther inItself : String) : M Info := do
  let ctx ← read
  let some i := ctx.infos[n]? |
    if ctx.extern.contains n then unsupported pos inOther else err pos s!"unknown rule {n}"
  if ctx.splicing.contains n then err pos inItself
  checkArity pos n i.params.length nargs
  return i

/-- Check that a control is used on a target it is defined for, one that may
be of one of the kinds `allowed` (ADR 0006). -/
def checkTarget (pos : Pos) (op : String) (target : Ty) (allowed : List DataKind) (what : String) :
    M Unit := do
  unless target.kinds.any allowed.contains do
    err pos s!".{op} is only defined for {what}"

/-- `x₁ ⊕ (x₂ ⊕ (… ⊕ xₙ))` for `f = ⊕`, or `empty` for no `x`. -/
def joinR {α : Type} (f : α → α → α) (empty : α) : List α → α
  | [] => empty
  | [x] => x
  | x :: xs => f x (joinR f empty xs)

/-- A type choice. A choice in CDDL has at least one alternative. -/
def altAll : List Ty → Ty := joinR .alt .any
def seqAll : List Group → Group := joinR .seq .empty
def altGAll : List Group → Group := joinR .alt .empty

def occ : Option Surface.Occ → Cwtch.Occ
  | none => .one
  | some .opt => .opt
  | some .plus => .some1
  | some (.star lo hi) => ⟨lo.getD 0, hi⟩

/-- `g` repeated by the occurrence indicator `o`, if there is one. -/
def repIf (o : Option Surface.Occ) (g : Group) : Group := if o.isSome then .rep (occ o) g else g

def kindOf (n : String) : M (Option Kind) := do
  let ctx ← read
  if (ctx.groupParams.lookup n).isSome then return some .group
  if ctx.params.contains n then return none
  return ctx.kinds[n]? <|> ctx.extern[n]?.map (·.kind)

/-- Whether `n` names a rule, local or external. -/
def isRule (n : String) : M Bool := do
  let ctx ← read
  return ctx.infos.contains n || ctx.extern.contains n

/-- Check the number of arguments of a reference to rule `n`, note the
reference, and give the name the core refers to it by. -/
def useRule (n : Name) (nargs : Nat) : M String := do
  let ctx ← read
  let (arity, cddlName) ← match ctx.infos[n.str]?, ctx.extern[n.str]? with
    | some i, _ => pure (i.params.length, n.str)
    | none, some e => pure (e.arity, e.cddlName)
    | none, none => err n.pos s!"unknown rule {n.str}"
  checkArity n.pos n.str arity nargs
  modify fun s => if s.depSet.contains n.str then s
    else { s with deps := s.deps.push n.str, depSet := s.depSet.insert n.str }
  return cddlName

/-- The value of the external integer rule the core refers to as `m`. -/
def externInt? (m : String) : M (Option Int) := do
  return (← read).externInts[m]?

/-- A float literal: the double nearest to it (ADR 0005). A literal beyond the
range of doubles is an error, rather than an infinity. -/
def floatLit (pos : Pos) (src : String) : M Num :=
  match Num.parse src with
  | none => err pos s!"{src} is not a number"
  | some n => match n.roundTo .double with
    | .num d => pure d
    | _ => err pos s!"{src} is beyond the range of a double-precision float"

def valueTy (pos : Pos) : Value → M Ty
  | .int i _ => pure (.intLit i)
  | .text s _ => pure (.textLit s)
  | .float src => return .floatLit (← floatLit pos src)
  | .bytes _ b _ => pure (.bytesLit b)

/-- `#mt` or `#mt.ai` (RFC 8610 §3.6): a major type, with an additional
information value. -/
def major : Nat → Option Nat → Pos → M Ty
  | 0, none, _ => pure .uint
  | 1, none, _ => pure .nint
  | 2, none, _ => pure .bstr
  | 3, none, _ => pure .tstr
  | 4, none, _ => pure (.array (.entry .many .any))
  | 5, none, _ => pure (.map (.kv .many .any .any false))
  | 7, some 20, _ => pure (.boolLit false)
  | 7, some 21, _ => pure (.boolLit true)
  | 7, some 22, _ => pure .null
  | 7, some 25, _ => pure (.floatW .half)
  | 7, some 26, _ => pure (.floatW .single)
  | 7, some 27, _ => pure (.floatW .double)
  | 7, some 23, _ => pure .undefined
  | 6, none, _ => pure (.tagIn .uint .any)
  | 6, some n, _ => pure (.tag n .any)
  -- Any simple value or float (a float of any width fits in a double).
  | 7, none, _ => pure (.alt (.simpleIn 0 255) (.floatW .double))
  | 7, some 24, _ => pure (.simpleIn 32 255)
  | 7, some ai, pos =>
    if ai < 20 then pure (.simpleIn ai ai)
    else err pos s!"#7.{ai} isn't a value: the additional information {ai} is reserved"
  -- `#mt.ai` for the other major types: the items whose argument can be
  -- written with additional information `ai` (RFC 8610 §2.2.3, §3.6), so
  -- `#0.24` is 0 to 255, preferred serialization or not.
  | mt, some ai, pos => do
    let (lo, hi) ← match ai with
      | 24 => pure (0, 2 ^ 8 - 1)
      | 25 => pure (0, 2 ^ 16 - 1)
      | 26 => pure (0, 2 ^ 32 - 1)
      | 27 => pure (0, 2 ^ 64 - 1)
      | 31 =>
        if 2 ≤ mt && mt ≤ 5 then unsupported pos s!"#{mt}.31: indefinite lengths, which validation can't see"
        else err pos s!"#{mt}.31 isn't a value: the additional information 31 is reserved for major type {mt}"
      | _ =>
        if ai < 24 then pure (ai, ai)
        else err pos s!"#{mt}.{ai} isn't a value: the additional information {ai} is reserved"
    match mt with
    | 0 => return if lo == hi then .intLit lo else .range lo hi
    | 1 => return if lo == hi then .intLit (-1 - lo) else .range (-1 - (hi : Int)) (-1 - (lo : Int))
    | 2 => return .size .bstr lo hi
    | 3 => return .size .tstr lo hi
    | 4 => return .array (.entry ⟨lo, some hi⟩ .any)
    | 5 => return .map (.kv ⟨lo, some hi⟩ .any .any false)
    | _ => err pos s!"#{mt}.{ai}: there is no major type {mt}"
  | mt, none, pos => err pos s!"#{mt}: there is no major type {mt}"

mutual
/-- Rule `n` of these files, used as a type with arguments `args`: its
definitions, lowered, with references to rules that are just another name
followed (`unalias`). `inOther` and `inItself` are as for `ruleInfo`; a chain
of names that comes back to a rule on it is the second. -/
partial def ruleTy (n : String) (pos : Pos) (args : List (Ty ⊕ Group)) (inOther inItself : String) :
    M Ty := do
  let i ← ruleInfo n pos args.length inOther inItself
  if (← read).kinds[n]? == some .group then err pos s!"{n} is a group, but a type is expected here"
  withReader (bind i args n) do
    unalias pos inOther inItself ((← bodiesType i).subst (tyArgs args))

/-- `t`, or, if it refers to a rule of these files, what that rule lowers to,
following references until one isn't to a rule of these files. -/
partial def unalias (pos : Pos) (inOther inItself : String) : Ty → M Ty
  | .ref m as => do
    if (← read).infos.contains m then ruleTy m pos (as.map .inl) inOther inItself
    else return .ref m as
  | t => return t

/-- The value of rule `n`, if it lowers to an integer: `n = 10`, `n = (10)`,
`n = m` with `m = 10`, `n = #0.10`, or an external integer rule. -/
partial def intValue? (n : Name) : M (Option Int) := do
  let ctx ← read
  unless ctx.infos.contains n.str do return ctx.extern[n.str]?.bind (·.int?)
  let s ← get
  if let some v := s.ints[n.str]? then return v
  -- A rule that refers back to itself on the way is not an integer.
  if s.probing.contains n.str then return none
  set { s with probing := s.probing.insert n.str }
  -- A rule that can't be lowered, or is generic, is not an integer here; its
  -- own problems are reported with it. It is lowered on its own, whatever is
  -- being lowered now, so that its value can be kept.
  let v ← try
      match ← withReader ({ · with splicing := [] }) (ruleTy n.str n.pos [] "" "") with
      | .intLit i => pure (some i)
      | .ref m [] => externInt? m
      | _ => pure none
    catch _ => pure none
  -- What the rule refers to is not referred to by the rule being lowered.
  modify fun t => { t with deps := s.deps, depSet := s.depSet }
  modify fun t => { t with probing := t.probing.erase n.str, ints := t.ints.insert n.str v }
  return v

/-- A range bound: an integer, or the name of an integer rule. -/
partial def bound (t : Type2) : M Int := do
  match t with
  | .value (.int i _) _ => return i
  | .value (.float _) pos => err pos "a range can't mix an integer and a float bound"
  | .ref n [] =>
    match ← intValue? n with
    | some i => return i
    | none => err n.pos s!"{n.str} is not defined as an integer, so it can't bound a range"
  | .value _ pos => err pos "a range bound must be an integer"
  | _ => err (← read).rulePos "a range bound must be an integer or the name of one"

/-- What `~n` exposes (RFC 8610 §3.7), from what `n` lowers to: the type
inside a tag, or the group inside an array or a map. -/
partial def unwrapped (n : Name) (args : List (Ty ⊕ Group)) : M (Ty ⊕ Group) := do
  let ctx ← read
  let inOther (m : String) := s!"~{n.str}: {m} is defined in another block or module, so its group isn't known here"
  let notWrapped := s!"{n.str} is not an array, a map or a tag, so it can't be unwrapped"
  if ctx.kinds[n.str]? == some .group then err n.pos notWrapped
  let t ← if ctx.infos.contains n.str then
      ruleTy n.str n.pos args (inOther n.str) s!"~{n.str} refers to itself"
    else if ctx.extern.contains n.str then unsupported n.pos (inOther n.str)
    else match primitive n.str <|> prelude n.str with
      | some t => if args.isEmpty then pure t else err n.pos s!"{n.str} is not generic"
      | none => err n.pos s!"unknown rule {n.str}"
  match t with
  | .tagIn _ t => return .inl t
  | .array g | .map g => return .inr g
  -- A chain of names that ends at an external rule.
  | .ref m _ => unsupported n.pos (inOther m)
  | _ => err n.pos notWrapped

partial def ty0 : Type0 → M Ty
  | .choice alts => return altAll (← alts.mapM ty1)

partial def ty1 : Type1 → M Ty
  | .plain t => ty2 t
  | .range lo incl hi => do
    -- A bound that is a generic parameter is only known once it is replaced.
    let paramOf : Type2 → M (Option Nat) := fun
      | .ref n [] => return (← read).params.idxOf? n.str
      | _ => return none
    -- Float bounds make a range of floats.
    if let (.value (.float l) lp, .value (.float h) hp) := (lo, hi) then
      return .rangeF (← floatLit lp l) (← floatLit hp h) incl
    match ← paramOf lo, ← paramOf hi with
    | none, none =>
      let l ← bound lo
      let h ← bound hi
      return .range l (if incl then h else h - 1)
    | pl, ph =>
      let side (p : Option Nat) (t : Type2) : M Ty := do
        match p with
        | some i => return .param i
        | none => return .intLit (← bound t)
      return .rangeOf (← side pl lo) (← side ph hi) incl
  | .ctrl t op arg => ctrl t op arg

/-- `t .op arg`, a control operator (RFC 8610 §3.8). -/
partial def ctrl (t : Type2) (op : Name) (arg : Type2) : M Ty := do
  match op.str with
  | "size" => size op (← ty2 t) arg
  | "cbor" | "cborseq" =>
    let base ← ty2 t
    checkTarget op.pos op.str base [.bytes] "byte strings"
    return .cbor base (← ty2 arg) (op.str == "cborseq")
  -- RFC 8610 §3.8.5: both have the semantics of an intersection.
  | "and" | "within" => return .and (← ty2 t) (← ty2 arg)
  | "bits" => return .bits (← ty2 t) (← ty2 arg)
  -- RFC 8610 §3.8.3, with the expression as a text literal.
  | "regexp" =>
    let base ← ty2 t
    match arg with
    | .value (.text p _) pos =>
      match Regex.parse p with
      | .ok r => return .and base (.regexp p (.ofRegex r))
      | .error e =>
        if e.unsupported then unsupported pos s!".regexp with {e.msg}"
        else err pos s!"this is not a regular expression .regexp accepts: {e.msg}"
    | _ => err op.pos ".regexp needs a text string, the regular expression"
  -- RFC 8610 §3.8.6, with a controller that is a single integer.
  | "lt" | "le" | "gt" | "ge" =>
    let cmp : CmpOp := match op.str with
      | "lt" => .lt | "le" => .le | "gt" => .gt | _ => .ge
    let base ← ty2 t
    checkTarget op.pos op.str base DataKind.numbers "numbers"
    let n ← match arg with
      | .value (.float src) pos => floatLit pos src
      | _ => pure (Num.ofInt (← bound arg))
    return .and base (.cmp cmp n)
  -- `.default` implies `.ne` (§3.8.6): the default value isn't sent.
  | "eq" | "ne" | "default" =>
    let base ← ty2 t
    let eq := op.str == "eq"
    let some c ← controllerValue arg |
      err op.pos s!".{op.str} needs a single value as its controller: a number, a text or byte string, true, false, null, undefined, or an array, map or tag of them"
    return .and base (if eq then .eqVal c else .neVal c)
  | o => unsupported op.pos s!"the control operator .{o}"

/-- `base .size arg` (RFC 8610 §3.8.1), where `op` is the `.size` itself. -/
partial def size (op : Name) (base : Ty) (arg : Type2) : M Ty := do
  checkTarget op.pos "size" base [.uint, .bytes, .text] "text strings, byte strings and unsigned integers"
  let nat (i : Int) : M Nat := do
    if i < 0 then err op.pos ".size can't be negative" else pure i.toNat
  -- The controller is a type: a choice of sizes and ranges of sizes. Each
  -- is a span `lo .. hi`, or none if it is empty.
  let span : Type1 → M (Option (Nat × Nat))
    | .range lo incl hi => do
      let l ← nat (← bound lo)
      let h ← bound hi
      let h := if incl then h else h - 1
      return if h < l then none else some (l, h.toNat)
    | .plain t2 => do let n ← nat (← bound t2); return some (n, n)
    | _ => err op.pos ".size needs a size, a range of sizes, or a choice of them"
  let alts : List Type1 := match arg with
    | .paren (.choice ts) => ts
    | t2 => [.plain t2]
  let spans := (← alts.mapM span).filterMap id
  if spans.isEmpty then return .nothing ".size with no sizes"
  return .and base (altAll (spans.map fun (l, h) => .sizeIn l h))

/-- The single value the controller of `.eq`, `.ne` or `.default` stands for, as
a data item: its type, lowered, if that has one value (`Ty.singleton?`),
following a rule it names to what that rule lowers to. -/
partial def controllerValue (t : Type2) : M (Option CBOR) := do
  let ty ← ty2 t
  let ty ← try unalias (← read).rulePos "" "" ty catch _ => pure ty
  return ty.singleton?

/-- A generic argument, which must be a type. -/
partial def arg (t : Type1) : M Ty := do
  if let .plain (.ref n _) := t then
    if (← kindOf n.str) == some .group then
      unsupported n.pos s!"a group ({n.str}) as a generic argument"
  -- An integer rule is passed as its value, so that it can bound a range.
  if let .plain (.ref n []) := t then
    unless (← read).params.contains n.str do
      if let some i ← intValue? n then
        if ← isRule n.str then discard <| useRule n 0
        return .intLit i
  ty1 t

partial def ref (n : Name) (args : List Type1) : M Ty := do
  let ctx ← read
  if (ctx.groupParams.lookup n.str).isSome then
    err n.pos s!"{n.str} is bound to a group, so it can't be used as a type"
  if let some i := ctx.params.idxOf? n.str then
    unless args.isEmpty do err n.pos s!"{n.str} is a generic parameter, so it takes no arguments"
    return .param i
  if ← isRule n.str then
    if (← kindOf n.str) == some .group then
      err n.pos s!"{n.str} is a group, but a type is expected here; wrap it as [{n.str}] or \{{n.str}}"
    let as ← args.mapM argOf
    if as.all (·.isLeft) then
      let target ← useRule n args.length
      return .ref target (as.filterMap (·.getLeft?))
    match ← instantiate n.str n.pos as with
    | .inl t => return t
    | .inr _ => err n.pos s!"{n.str} is a group, but a type is expected here"
  if let some t := primitive n.str <|> prelude n.str then
    unless args.isEmpty do err n.pos s!"{n.str} is not generic"
    return t
  -- A socket with nothing plugged in is an empty choice (RFC 8610 §3.9).
  if n.str.startsWith "$" then return .nothing n.str
  err n.pos s!"unknown rule {n.str}"

partial def ty2 : Type2 → M Ty
  | .value v pos => valueTy pos v
  | .ref n args => ref n args
  | .paren t => ty0 t
  | .map g => .map <$> grp g
  | .array g => .array <$> grp g
  | .unwrap n args => do
    -- `~t` for a tag `t` is the type inside it; otherwise `~` exposes a group.
    match ← unwrapped n (← args.mapM argOf) with
    | .inl t => return t
    | .inr _ => err n.pos s!"~{n.str} is a group, so it can only be an entry of a group"
  | .enum g pos => do choiceOf pos (← grp g)
  | .enumRef n args => do
    unless (← kindOf n.str) == some .group do
      err n.pos s!"{n.str} is not a group, so & can't make a choice from it"
    choiceOf n.pos (← ruleGroup n.str n.pos (← args.mapM argOf))
  | .tag (some n) t _ => .tag n <$> ty0 t
  | .tag none t _ => .tagIn .uint <$> ty0 t
  | .tagOf num t pos => do
    let c ← ty0 t
    -- A choice of numbers is a choice of tags; each must be primitive.
    let rec tags : Ty → M Ty
      | .alt a b => return .alt (← tags a) (← tags b)
      | n => if n.isPrim then pure (.tagIn n c)
        else err pos "the number of a tag must be a choice of integers, ranges or primitive types such as uint"
    tags (← ty0 num)
  | .major mt ai pos => major mt ai pos
  | .any _ => pure .any

partial def grp : Group0 → M Group
  | .choice alts => return altGAll (← alts.mapM fun items => return seqAll (← items.mapM (entry ·.entry)))

/-- The group rule `n` of these files defines, with arguments `args`, for `&`. -/
partial def ruleGroup (n : String) (pos : Pos) (args : List (Ty ⊕ Group)) : M Group := do
  let i ← ruleInfo n pos args.length
    s!"&{n}: {n} is defined in another block or module, so its group isn't known here"
    s!"&{n} refers to itself"
  let g ← withReader (bind i args n) (bodiesGroup i)
  return g.subst (tyArgs args)

/-- A generic argument: a type, or a group (a group rule, or a parameter bound
to one). -/
partial def argOf (t : Type1) : M (Ty ⊕ Group) := do
  if let .plain (.ref n args) := t then
    if let some g := (← read).groupParams.lookup n.str then return .inr g
    if (← kindOf n.str) == some .group then
      return .inr (← entry (.member none none (.ofType2 (.ref n args))))
  return .inl (← arg t)

/-- Rule `n` used with arguments some of which are groups: its body, lowered
with its parameters bound to the arguments, as if there were rules
`parameter = argument` (RFC 8610 §3.10). -/
partial def instantiate (n : String) (pos : Pos) (args : List (Ty ⊕ Group)) : M (Ty ⊕ Group) := do
  let i ← ruleInfo n pos args.length
    s!"group arguments to {n}, which is defined in another block or module"
    s!"{n} is used with group arguments inside itself"
  let isGroup := (← read).kinds[n]? == some .group
  withReader (bind i args n) do
    if isGroup then return .inr ((← bodiesGroup i).subst (tyArgs args))
    else return .inl ((← bodiesType i).subst (tyArgs args))

/-- The definitions of rule `i`, as a group choice. -/
partial def bodiesGroup (i : Info) : M Group := do
  return altGAll (← i.bodies.mapM fun
    | .type t => entry (.member none none t)
    | .group e => entry e)

/-- The definitions of rule `i`, as a type choice. -/
partial def bodiesType (i : Info) : M Ty := do
  return altAll (← i.bodies.mapM fun
    | .type t => ty0 t
    | .group _ => err i.pos s!"{i.name} is a type, but this definition is a group")

/-- The type choice of the values of the entries of `g`, for `&`. -/
partial def choiceOf (pos : Pos) (g : Group) : M Ty := do
  let rec values : Group → M (List Ty)
    | .empty => pure []
    | .entry _ t => pure [t]
    | .kv _ _ v _ => pure [v]
    | .seq a b | .alt a b => return (← values a) ++ (← values b)
    | .ref m as => do values (← ruleGroup m pos (as.map .inl))
    | .rep _ g => values g
  match ← values g with
  -- No entries: an empty choice, which matches nothing (RFC 8610 §2.2.2.2).
  | [] => return .nothing "&()"
  | ts => return altAll ts

partial def entry : Entry → M Group
  | .member o none t => do
    -- `~name` splices in the group inside an array or map.
    if let .choice [.plain (.unwrap n args)] := t then
      let g := match ← unwrapped n (← args.mapM argOf) with
        | .inl t => .entry .one t
        | .inr g => g
      return repIf o g
    -- The name of a group rule (or of a parameter bound to a group) splices
    -- that group in.
    if let some (n, args) := t.asRef? then
      if let some g := (← read).groupParams.lookup n.str then
        unless args.isEmpty do err n.pos s!"{n.str} is a generic parameter, so it takes no arguments"
        return repIf o g
      if (← kindOf n.str) == some .group then
        let as ← args.mapM argOf
        let g ← if as.all (·.isLeft) then do
            let target ← useRule n args.length
            pure (Group.ref target (as.filterMap (·.getLeft?)))
          else match ← instantiate n.str n.pos as with
            | .inr g => pure g
            | .inl _ => err n.pos s!"{n.str} is a type, but a group is expected here"
        return repIf o g
      -- A group socket with nothing plugged in is an empty group choice
      -- (RFC 8610 §3.9): an entry that matches nothing, in an array or a map.
      if n.str.startsWith "$$" && !(← isRule n.str) then
        return .kv (occ o) (.nothing n.str) (.nothing n.str) false
    return .entry (occ o) (← ty0 t)
  -- A bareword key is the text, with a cut (RFC 8610 §3.5.4).
  | .member o (some (.bare n)) t => return .kv (occ o) (.textLit n.str) (← ty0 t) true
  | .member o (some (.value v pos)) t => return .kv (occ o) (← valueTy pos v) (← ty0 t) true
  | .member o (some (.type k cut)) t => return .kv (occ o) (← ty1 k) (← ty0 t) cut
  | .group none g _ => grp g
  | .group (some o) g _ => return .rep (occ (some o)) (← grp g)
end

def lowerRule (i : Info) (k : Kind) : M Cwtch.Rule := do
  let arity := i.params.length
  match k with
  | .type => return .type arity (← bodiesType i)
  | .group => return .group arity (← bodiesGroup i)

/-- Resolve the rules of one or more files, taken together. Names that are
not among these rules may refer to the rules in `extern`. -/
def resolve (rules : List Surface.Rule) (extern : Std.HashMap String Extern := {}) :
    Resolved := Id.run do
  let (order, infos, diags) := gather rules
  let kinds := kinds infos extern
  let externInts := externIntsOf extern
  let mut out : Std.HashMap String (Except Diag (Cwtch.Rule × Array String)) := {}
  -- The values of integer rules, kept from one rule to the next.
  let mut ints : Std.HashMap String (Option Int) := {}
  for n in order do
    let some i := infos[n]? | continue
    let k := kinds[n]?.getD .type
    let ctx : Ctx := { infos, kinds, extern, externInts, params := i.params, rulePos := i.pos }
    match ((lowerRule i k).run ctx).run { ints } with
    | .ok (rule, s) =>
      ints := s.ints
      out := out.insert n (.ok (rule, s.deps))
    | .error d => out := out.insert n (.error d)
  return { order, infos, kinds, rules := out, diags, extern, externInts, ints }

/-! ## Using the result -/

namespace Resolved

/-- Rule `n` in the core, with the rules it refers to, or its first problem. -/
def rule? (r : Resolved) (n : String) : Option (Except Diag (Cwtch.Rule × Array String)) :=
  r.rules[n]?

/-- The value of rule `n`, if it is an integer as a range bound reads one
(`Resolve.intValue?`): `n = 10`, or `n = m` with `m` an integer rule, here or
external. -/
def intValue? (r : Resolved) (n : String) : Option Int :=
  if let some v := r.ints[n]? then v else
  let pos := (r.infos[n]?.map (·.pos)).getD {}
  let ctx : Ctx :=
    { infos := r.infos, kinds := r.kinds, extern := r.extern, externInts := r.externInts,
      params := [], rulePos := pos }
  match ((Resolve.intValue? { str := n, pos }).run ctx).run { ints := r.ints } with
  | .ok (v, _) => v
  | .error _ => none

/-- Every problem found, in the order of the rules. -/
def problems (r : Resolved) : Array Diag :=
  r.diags ++ r.order.filterMap fun n => match r.rule? n with
    | some (.error d) => some d
    | _ => none

/-- The first rule, which RFC 8610 takes as the root. -/
def firstRule? (r : Resolved) : Option String := r.order[0]?

/-- The schema made of `root` and every rule it uses, or the problems in
those rules. External rules are left out: they are not known here. -/
def schema (r : Resolved) (root : String) : Except (Array Diag) Schema := Id.run do
  let some i := r.infos[root]? | return .error #[{ pos := {}, msg := s!"there is no rule {root}" }]
  if r.kinds[root]? == some .group then
    return .error #[{ pos := i.pos, msg := s!"{root} is a group, so data can't be checked against it; use a type" }]
  unless i.params.isEmpty do
    return .error #[{ pos := i.pos, msg := s!"{root} is generic, so data can't be checked against it" }]
  let mut seen : Std.HashSet String := {}
  -- Breadth first: `todo` is a queue, of the names from `next` on.
  let mut todo := #[root]
  let mut next := 0
  let mut out : Array (String × Cwtch.Rule) := #[]
  let mut errs : Array Diag := #[]
  while h : next < todo.size do
    let n := todo[next]
    next := next + 1
    if seen.contains n then continue
    seen := seen.insert n
    match r.rule? n with
    | some (.ok (rule, deps)) =>
      out := out.push (n, rule)
      todo := todo ++ deps
    | some (.error d) => errs := errs.push d
    | none => pure ()
  if errs.isEmpty then return .ok { rules := out.toList, root }
  return .error errs

/-- The rules that can be used: those that were lowered, and whose
dependencies can all be used. External rules can always be used. -/
def usable (r : Resolved) : Std.HashSet String := Id.run do
  -- Start from the rules that lowered, and drop any that use a dropped one.
  let mut ok : Std.HashSet String := {}
  -- The rules that use each rule.
  let mut users : Std.HashMap String (Array String) := {}
  for n in r.order do
    if let some (.ok (_, deps)) := r.rules[n]? then
      ok := ok.insert n
      for d in deps do
        users := users.alter d fun us => some ((us.getD #[]).push n)
  -- The rules that can't be used, whose users are still to be dropped.
  let mut todo : Array String := r.order.filter fun n => !ok.contains n
  while let some d := todo.back? do
    todo := todo.pop
    if r.extern.contains d then continue
    for n in users[d]?.getD #[] do
      if ok.contains n then
        ok := ok.erase n
        todo := todo.push n
  return ok

end Resolved

end Cwtch.Resolve
