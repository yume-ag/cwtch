import Std.Data.HashMap
import Cwytch.Ast
import Cwytch.Surface
import Cwytch.Format
import Cwytch.Semantics

/-!
# From CDDL as written to the core

Lowers the syntax tree of `Cwytch.Surface` to the core fragment of
`Cwytch.Ast`:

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

The meaning given to CDDL here is the one of `Cwytch.Semantics`. Cuts are
kept (`^ =>`, and `:` keys); `.default` is dropped, since it doesn't change
which values match.
-/

namespace Cwytch.Resolve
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

inductive Kind where
  | type
  | group
  deriving Repr, Inhabited, BEq

instance : ToString Kind := ⟨fun | .type => "type" | .group => "group"⟩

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

/-- A rule defined elsewhere, such as in another `cddl` block, that the rules
being resolved may refer to. Rules being resolved take precedence over
external ones of the same name, and external rules over the prelude. -/
structure Extern where
  /-- Its name in CDDL, which references to it in the core use. -/
  cddlName : String
  kind : Kind
  arity : Nat
  /-- Its value, if it is an integer, for range bounds. -/
  int? : Option Int := none
  deriving Repr, Inhabited

/-- The result of resolving a file. -/
structure Resolved where
  /-- Rule names, in the order they first appear. -/
  order : Array String
  infos : Std.HashMap String Info
  kinds : Std.HashMap String Kind
  /-- Each rule in the core, with the rules it refers to, or the first
  problem found in it. -/
  rules : Std.HashMap String (Except Diag (Cwytch.Rule × Array String))
  /-- Problems with the definitions themselves, such as a rule defined twice. -/
  diags : Array Diag
  /-- The external rules, by the name they are referred to with. Rules
  refer to them by that name too (in the deps of `rules`). -/
  extern : Std.HashMap String Extern := {}

/-! ## Gathering definitions -/

/-- A definition as text, to tell whether two are the same expression: `none`
if it holds comments (which are then taken to differ). -/
def bodyText (params : List String) : Surface.Body → Option String
  | .type t => (s!"{params}=" ++ ·) <$> Format.flatT0 t
  | .group e => (s!"{params}=(" ++ ·) <$> Format.flatEntry e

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
        let same := match i.bodies.head?, bodyText params r.body with
          | some b, some t => bodyText i.params b == some t
          | _, _ => false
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
  let pair (a b : String) := Ty.array (.seq (.entry .one (some a) int) (.entry .one (some b) integer))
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


/-- Whether `~n` exposes a type: whether rule `n`, following rules that are just
another name, is a tag (RFC 8610 §3.7: `~` exposes the group of an array or
a map, and the type of a tag). `fuel` bounds the chain. -/
def unwrapsTag (infos : Std.HashMap String Info) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, n => match infos[n]? with
    | some { bodies := [.type (.choice [.plain (.tag ..)])], .. } => true
    | some { bodies := [.type (.choice [.plain (.ref m [])])], params := [], .. } =>
      unwrapsTag infos fuel m.str
    | none => (prelude n matches some (.tag ..))
    | _ => false

/-- Whether each rule is a type or a group. A rule that is just another
name is whatever that name is. -/
def kinds (infos : Std.HashMap String Info) (extern : Std.HashMap String Extern := {}) :
    Std.HashMap String Kind :=
  -- A chain of names visits each local rule at most once, then maybe an
  -- external one.
  infos.fold (fun m n _ => m.insert n (go (infos.size + 1) [] n)) {}
where
  go : Nat → List String → String → Kind
    | 0, _, _ => .type
    | fuel + 1, seen, n =>
      match infos[n]? with
      | none => (extern[n]?.map (·.kind)).getD .type
      | some i =>
        match i.explicit, i.bodies with
        | some k, _ => k
        | none, [.type t] =>
          -- `~x` is a group, or a type if `x` is a tag.
          if let .choice [.plain (.unwrap m _)] := t then
            if unwrapsTag infos (infos.size + 1) m.str then .type else .group else
          match t.asRef? with
          | some (m, _) =>
            if i.params.contains m.str || seen.contains n then .type
            else go fuel (n :: seen) m.str
          | none => .type
        | none, _ => .type

/-! ## Byte string literals -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Hex digits, ignoring whitespace. -/
def decodeHex (s : String) : Option (List UInt8) := do
  let ds ← (s.toList.filter (!·.isWhitespace)).mapM hexVal
  pairs ds
where
  pairs : List Nat → Option (List UInt8)
    | [] => some []
    | [_] => none
    | hi :: lo :: ds => return (hi * 16 + lo).toUInt8 :: (← pairs ds)

/-- The text of a prefixed byte string without its comments, which, like
whitespace, it can hold (RFC 8610 §3.1, RFC 9682). -/
def dropComments (s : String) : String :=
  String.ofList (go s.toList false)
where
  go : List Char → Bool → List Char
    | '\n' :: cs, _ => '\n' :: go cs false
    | ';' :: cs, _ => go cs true
    | c :: cs, inComment => if inComment then go cs true else c :: go cs false
    | [], _ => []

/-- Base64, in either the standard or the URL-safe alphabet, ignoring
whitespace and padding. -/
def decodeBase64 (s : String) : Option (List UInt8) := do
  let val (c : Char) : Option Nat :=
    if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
    else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
    else if c == '+' || c == '-' then some 62
    else if c == '/' || c == '_' then some 63
    else none
  let ds ← (s.toList.filter fun c => !c.isWhitespace && c != '=').mapM val
  if ds.length % 4 == 1 then none
  return quads ds
where
  /-- Four digits are 24 bits, three bytes; a final group of two or three
  digits gives one or two bytes. -/
  quads : List Nat → List UInt8
    | a :: b :: c :: d :: ds =>
      let n := ((a * 64 + b) * 64 + c) * 64 + d
      (n / 65536).toUInt8 :: (n / 256 % 256).toUInt8 :: (n % 256).toUInt8 :: quads ds
    | [a, b, c] =>
      let n := (a * 64 + b) * 64 + c
      [(n / 1024).toUInt8, (n / 4 % 256).toUInt8]
    | [a, b] => [((a * 64 + b) / 16).toUInt8]
    | _ => []

/-- The bytes of `'text'`: its UTF-8, with `\'` and `\\` unescaped. -/
partial def decodeQuoted (s : String) : List UInt8 :=
  (String.ofList (go s.toList)).toUTF8.toList
where
  hex4 (cs : List Char) : Nat :=
    (cs.take 4).foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - '0'.toNat else (c.toNat ||| 0x20) - 'a'.toNat + 10)) 0
  go : List Char → List Char
    | '\\' :: 'u' :: cs =>
      let u := hex4 cs
      match cs.drop 4 with
      | '\\' :: 'u' :: ls =>
        if 0xD800 ≤ u && u < 0xDC00 then
          Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (hex4 ls - 0xDC00)) :: go (ls.drop 4)
        else Char.ofNat u :: go (cs.drop 4)
      | _ => Char.ofNat u :: go (cs.drop 4)
    | '\\' :: c :: cs =>
      let e := match c with
        | 'b' => '\x08' | 'f' => '\x0c' | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | c => c
      e :: go cs
    | c :: cs => c :: go cs
    | [] => []

/-! ## Lowering -/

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
def _root_.Cwytch.Ty.kinds : Ty → List DataKind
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

/-- The state is the names of the rules referred to so far. -/
abbrev M := ReaderT Ctx (StateT (Array String) (Except Diag))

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

/-- Check that a control is used on a target it is defined for, one that may
be of one of the kinds `allowed` (ADR 0006). -/
def checkTarget (pos : Pos) (op : String) (target : Ty) (allowed : List DataKind) (what : String) :
    M Unit := do
  unless target.kinds.any allowed.contains do
    err pos s!".{op} is only defined for {what}"

def altAll : List Ty → Ty
  | [] => .any  -- not reached: a choice has at least one alternative
  | [t] => t
  | t :: ts => .alt t (altAll ts)

def seqAll : List Group → Group
  | [] => .empty
  | [g] => g
  | g :: gs => .seq g (seqAll gs)

def altGAll : List Group → Group
  | [] => .empty
  | [g] => g
  | g :: gs => .alt g (altGAll gs)

def occ : Option Surface.Occ → Cwytch.Occ
  | none => .one
  | some .opt => .opt
  | some .plus => .some1
  | some (.star lo hi) => ⟨lo.getD 0, hi⟩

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
  unless arity == nargs do
    if arity == 0 then err n.pos s!"{n.str} is not generic, but is given {nargs} argument(s)"
    else err n.pos s!"{n.str} takes {arity} argument(s), but is given {nargs}"
  modify fun deps => if deps.contains n.str then deps else deps.push n.str
  return cddlName

/-- The value of an integer rule, following names (`a = b`, `b = 10`). -/
def intRule? (infos : Std.HashMap String Info) (extern : Std.HashMap String Extern) :
    Nat → String → Option Int
  | 0, _ => none
  | fuel + 1, n => do
    let some i := infos[n]? | (extern[n]?.bind (·.int?))
    let [.type t] := i.bodies | none
    unless i.params.isEmpty do none
    match t.asInt? with
    | some v => some v
    | none => do
      let (m, []) ← t.asRef? | none
      intRule? infos extern fuel m.str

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
  | .bytes .utf8 src => pure (.bytesLit (decodeQuoted src))
  | .bytes .hex src => match decodeHex (dropComments src) with
    | some b => pure (.bytesLit b)
    | none => err pos "a hex byte string needs an even number of hex digits"
  | .bytes .base64 src => match decodeBase64 (dropComments src) with
    | some b => pure (.bytesLit b)
    | none => err pos "this is not valid base64"

/-- A range bound: an integer, or the name of an integer rule. -/
def bound (t : Type2) : M Int := do
  match t with
  | .value (.int i _) _ => return i
  | .value (.float _) pos => err pos "a range can't mix an integer and a float bound"
  | .ref n [] =>
    let ctx ← read
    match intRule? ctx.infos ctx.extern (ctx.infos.size + 1) n.str with
    | some i => return i
    | none => err n.pos s!"{n.str} is not defined as an integer, so it can't bound a range"
  | .value _ pos => err pos "a range bound must be an integer"
  | _ => err (← read).rulePos "a range bound must be an integer or the name of one"

mutual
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
  | .ctrl t op arg => do
    match op.str with
    | "size" =>
      let base ← ty2 t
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
        | .ok r => return .and base (.regexp p r)
        | .error e =>
          if e.endsWith " is not supported yet" then
            unsupported pos s!".regexp with {(e.dropEnd " is not supported yet".length).toString}"
          else err pos s!"this is not a regular expression .regexp accepts: {e}"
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

/-- The single value the controller of `.eq`, `.ne` or `.default` stands for, as
a data item, if it is one: a number, a text or byte string, `true`, `false`,
`null`, `undefined`, the name of an integer rule, or an array, map or tag of
such values. -/
partial def controllerValue : Type2 → M (Option CBOR)
  | .value (.float src) pos => do
    return some (.float .double (← floatLit pos src).toDoubleBits)
  | .value v pos => do
    match ← valueTy pos v with
    | .intLit i => return some (CBOR.ofInt i)
    | .textLit s => return some (.text s)
    | .bytesLit b => return some (.bytes b)
    | _ => return none
  | .ref n [] => do
    match n.str with
    | "true" => return some (.bool true)
    | "false" => return some (.bool false)
    | "null" | "nil" => return some .null
    | "undefined" => return some .undefined
    | _ => try return some (CBOR.ofInt (← bound (.ref n []))) catch _ => return none
  | .paren (.choice [.plain t]) => controllerValue t
  | .tag (some n) (.choice [.plain t]) _ => return (CBOR.tag n) <$> (← controllerValue t)
  | .array (.choice [items]) => do
    let vs ← items.mapM fun
      | .mk _ (.member none none (.choice [.plain t])) _ => controllerValue t
      | _ => return none
    return (vs.mapM id).map CBOR.array
  | .map (.choice [items]) => do
    let kvs ← items.mapM fun
      | .mk _ (.member none (some k) (.choice [.plain t])) _ => do
        let key ← match k with
          | .bare n => pure (some (CBOR.text n.str))
          | .value v pos => controllerValue (.value v pos)
          | .type (.plain kt) _ => controllerValue kt
          | _ => pure none
        return (·, ·) <$> key <*> (← controllerValue t)
      | _ => return none
    return (kvs.mapM id).map CBOR.map
  | _ => return none

/-- A generic argument, which must be a type. -/
partial def arg (t : Type1) : M Ty := do
  if let .plain (.ref n _) := t then
    if (← kindOf n.str) == some .group then
      unsupported n.pos s!"a group ({n.str}) as a generic argument"
  -- An integer rule is passed as its value, so that it can bound a range.
  if let .plain (.ref n []) := t then
    let ctx ← read
    unless ctx.params.contains n.str do
      if let some i := intRule? ctx.infos ctx.extern (ctx.infos.size + 1) n.str then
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
    if unwrapsTag (← read).infos ((← read).infos.size + 1) n.str then
      if let .entry .one none t ← ruleGroup n.str n.pos (← args.mapM argOf) true then return t
    err n.pos s!"~{n.str} is a group, so it can only be an entry of a group"
  | .enum g pos => do choiceOf pos (← grp g)
  | .enumRef n args => do
    unless (← kindOf n.str) == some .group do
      err n.pos s!"{n.str} is not a group, so & can't make a choice from it"
    choiceOf n.pos (← ruleGroup n.str n.pos (← args.mapM argOf) false)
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
  | .major 0 none _ => pure .uint
  | .major 1 none _ => pure .nint
  | .major 2 none _ => pure .bstr
  | .major 3 none _ => pure .tstr
  | .major 4 none _ => pure (.array (.entry .many none .any))
  | .major 5 none _ => pure (.map (.kv .many .any .any false))
  | .major 7 (some 20) _ => pure (.boolLit false)
  | .major 7 (some 21) _ => pure (.boolLit true)
  | .major 7 (some 22) _ => pure .null
  | .major 7 (some 25) _ => pure (.floatW .half)
  | .major 7 (some 26) _ => pure (.floatW .single)
  | .major 7 (some 27) _ => pure (.floatW .double)
  | .major 7 (some 23) _ => pure .undefined
  | .major 6 none _ => pure (.tagIn .uint .any)
  | .major 6 (some n) _ => pure (.tag n .any)
  -- Any simple value or float (a float of any width fits in a double).
  | .major 7 none _ => pure (.alt (.simpleIn 0 255) (.floatW .double))
  | .major 7 (some 24) _ => pure (.simpleIn 32 255)
  | .major 7 (some ai) pos =>
    if ai < 20 then pure (.simpleIn ai ai)
    else err pos s!"#7.{ai} isn't a value: the additional information {ai} is reserved"
  -- `#mt.ai` for the other major types: the items whose argument can be
  -- written with additional information `ai` (RFC 8610 §2.2.3, §3.6), so
  -- `#0.24` is 0 to 255, preferred serialization or not.
  | .major mt (some ai) pos => do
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
    | 4 => return .array (.entry ⟨lo, some hi⟩ none .any)
    | 5 => return .map (.kv ⟨lo, some hi⟩ .any .any false)
    | _ => err pos s!"#{mt}.{ai}: there is no major type {mt}"
  | .major mt none pos => err pos s!"#{mt}: there is no major type {mt}"
  | .any _ => pure .any

partial def grp : Group0 → M Group
  | .choice alts => return altGAll (← alts.mapM fun items => return seqAll (← items.mapM (entry ·.entry)))

/-- The group of rule `n` of these files, with arguments `args`: with `unwrap`,
the group inside its array or map; otherwise the group it defines. -/
partial def ruleGroup (n : String) (pos : Pos) (args : List (Ty ⊕ Group)) (unwrap : Bool) : M Group := do
  let ctx ← read
  let what := if unwrap then s!"~{n}" else s!"&{n}"
  let some i := ctx.infos[n]? |
    -- A tag from the prelude, such as `time`, unwraps to the type inside it.
    if let (true, some (.tag _ t)) := (unwrap, prelude n) then return .entry .one none t else
    if ctx.extern.contains n then
      unsupported pos s!"{what}: {n} is defined in another block or module, so its group isn't known here"
    else err pos s!"unknown rule {n}"
  if ctx.splicing.contains n then err pos s!"{what} refers to itself"
  unless i.params.length == args.length do
    err pos s!"{n} takes {i.params.length} argument(s), but is given {args.length}"
  let g ← withReader (bind i args n) do
    if unwrap then
      -- `~` strips one layer: the group of an array or a map, or the type of a
      -- tag (as an entry), following rules that are just another name.
      match i.bodies with
      | [.type (.choice [.plain (.array g)])] | [.type (.choice [.plain (.map g)])] => grp g
      | [.type (.choice [.plain (.tag _ t _)])] => return .entry .one none (← ty0 t)
      | [.type (.choice [.plain (.ref m [])])] =>
        if i.params.isEmpty && (← isRule m.str) then ruleGroup m.str pos [] true
        else err pos s!"{n} is not an array, a map or a tag, so it can't be unwrapped"
      | _ => err pos s!"{n} is not an array, a map or a tag, so it can't be unwrapped"
    else
      return altGAll (← i.bodies.mapM fun
        | .type t => entry (.member none none t)
        | .group e => entry e)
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
  let ctx ← read
  let some i := ctx.infos[n]? |
    if ctx.extern.contains n then
      unsupported pos s!"group arguments to {n}, which is defined in another block or module"
    else err pos s!"unknown rule {n}"
  if ctx.splicing.contains n then err pos s!"{n} is used with group arguments inside itself"
  unless i.params.length == args.length do
    err pos s!"{n} takes {i.params.length} argument(s), but is given {args.length}"
  withReader (bind i args n) do
    if ctx.kinds[n]? == some .group then
      return .inr ((altGAll (← i.bodies.mapM fun
        | .type t => entry (.member none none t)
        | .group e => entry e)).subst (tyArgs args))
    else
      return .inl ((altAll (← i.bodies.mapM fun
        | .type t => ty0 t
        | .group _ => err i.pos s!"{n} is a type, but this definition is a group")).subst (tyArgs args))

/-- The type choice of the values of the entries of `g`, for `&`. -/
partial def choiceOf (pos : Pos) (g : Group) : M Ty := do
  let rec values : Group → M (List Ty)
    | .empty => pure []
    | .entry _ _ t => pure [t]
    | .kv _ _ v _ => pure [v]
    | .seq a b | .alt a b => return (← values a) ++ (← values b)
    | .ref m as => do values (← ruleGroup m pos (as.map .inl) false)
    | .rep _ g => values g
  match ← values g with
  -- No entries: an empty choice, which matches nothing (RFC 8610 §2.2.2.2).
  | [] => return .nothing "&()"
  | ts => return altAll ts

partial def entry : Entry → M Group
  | .member o none t => do
    -- `~name` splices in the group inside an array or map.
    if let .choice [.plain (.unwrap n args)] := t then
      let g ← ruleGroup n.str n.pos (← args.mapM argOf) true
      return if o.isSome then .rep (occ o) g else g
    -- The name of a group rule (or of a parameter bound to a group) splices
    -- that group in.
    if let some (n, args) := t.asRef? then
      if let some g := (← read).groupParams.lookup n.str then
        unless args.isEmpty do err n.pos s!"{n.str} is a generic parameter, so it takes no arguments"
        return if o.isSome then .rep (occ o) g else g
      if (← kindOf n.str) == some .group then
        let as ← args.mapM argOf
        let g ← if as.all (·.isLeft) then do
            let target ← useRule n args.length
            pure (Group.ref target (as.filterMap (·.getLeft?)))
          else match ← instantiate n.str n.pos as with
            | .inr g => pure g
            | .inl _ => err n.pos s!"{n.str} is a type, but a group is expected here"
        return if o.isSome then .rep (occ o) g else g
      -- A group socket with nothing plugged in is an empty group choice
      -- (RFC 8610 §3.9): an entry that matches nothing, in an array or a map.
      if n.str.startsWith "$$" && !(← isRule n.str) then
        return .kv (occ o) (.nothing n.str) (.nothing n.str) false
    return .entry (occ o) none (← ty0 t)
  | .member o (some (.bare n)) t => return .entry (occ o) (some n.str) (← ty0 t)
  | .member o (some (.value v pos)) t => return .kv (occ o) (← valueTy pos v) (← ty0 t) true
  | .member o (some (.type k cut)) t => return .kv (occ o) (← ty1 k) (← ty0 t) cut
  | .group none g _ => grp g
  | .group (some o) g _ => return .rep (occ (some o)) (← grp g)
end

def lowerRule (i : Info) (k : Kind) : M Cwytch.Rule := do
  let arity := i.params.length
  match k with
  | .type =>
    let ts ← i.bodies.mapM fun
      | .type t => ty0 t
      | .group _ => err i.pos s!"{i.name} is a type, but this definition is a group"
    return .type arity (altAll ts)
  | .group =>
    let gs ← i.bodies.mapM fun
      | .type t => entry (.member none none t)
      | .group e => entry e
    return .group arity (altGAll gs)

/-- Resolve the rules of one or more files, taken together. Names that are
not among these rules may refer to the rules in `extern`. -/
def resolve (rules : List Surface.Rule) (extern : Std.HashMap String Extern := {}) :
    Resolved := Id.run do
  let (order, infos, diags) := gather rules
  let kinds := kinds infos extern
  let mut out : Std.HashMap String (Except Diag (Cwytch.Rule × Array String)) := {}
  for n in order do
    let some i := infos[n]? | continue
    let k := kinds[n]?.getD .type
    let ctx : Ctx := { infos, kinds, extern, params := i.params, rulePos := i.pos }
    out := out.insert n (((lowerRule i k).run ctx).run #[])
  return { order, infos, kinds, rules := out, diags, extern }

/-! ## Using the result -/

namespace Resolved

/-- Rule `n` in the core, with the rules it refers to, or its first problem. -/
def rule? (r : Resolved) (n : String) : Option (Except Diag (Cwytch.Rule × Array String)) :=
  r.rules[n]?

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
  let mut todo := [root]
  let mut out : Array (String × Cwytch.Rule) := #[]
  let mut errs : Array Diag := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match r.rule? n with
      | some (.ok (rule, deps)) =>
        out := out.push (n, rule)
        todo := todo ++ deps.toList
      | some (.error d) => errs := errs.push d
      | none => pure ()
  if errs.isEmpty then return .ok { rules := out.toList, root }
  return .error errs

/-- The rules that can be used: those that were lowered, and whose
dependencies can all be used. External rules can always be used. -/
def usable (r : Resolved) : Std.HashSet String := Id.run do
  -- Start from the rules that lowered, and drop any that use a dropped one,
  -- until nothing changes.
  let mut ok : Std.HashSet String := r.order.foldl (init := {}) fun s n =>
    match r.rule? n with | some (.ok _) => s.insert n | _ => s
  let mut changed := true
  let mut fuel := r.order.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for n in r.order do
      if ok.contains n then
        if let some (.ok (_, deps)) := r.rules[n]? then
          if deps.any fun d => !ok.contains d && !r.extern.contains d then
            ok := ok.erase n
            changed := true
  return ok

end Resolved

end Cwytch.Resolve
