import Cwtch.Util

/-!
# CDDL as written

The syntax tree of a CDDL file, following the grammar of RFC 8610
(Appendix B) as closely as is practical. `Cwtch.Parse` produces it,
`Cwtch.Format` prints it back, and `Cwtch.Resolve` lowers it to the core
fragment in `Cwtch.Ast`, reporting anything the core can't express yet.

Keeping the whole grammar here, rather than only what the core covers,
means any RFC 8610 file can be read and formatted, and the parts that aren't
supported yet are reported at their position instead of as parse errors.

Comments are kept where the formatter can put them back: before and after
each rule, and around each entry of a group. A comment anywhere else moves
to the nearest of those places.
-/

namespace Cwtch.Surface

/-- A position in a source file, for messages. Lines and columns count from 1. -/
structure Pos where
  file : String := ""
  line : Nat := 1
  col : Nat := 1
  deriving Repr, Inhabited, BEq

instance : ToString Pos where
  toString p := (if p.file.isEmpty then "" else p.file ++ ":") ++ s!"{p.line}:{p.col}"

/-- The line of a position, and its file if known, for messages that point
elsewhere: columns are counted differently by Lean and by this library. -/
def Pos.atLine (p : Pos) : String :=
  if p.file.isEmpty then s!"line {p.line}" else s!"{p.file}, line {p.line}"

/-- A name as it occurs in the source. -/
structure Name where
  str : String
  pos : Pos := {}
  deriving Repr, Inhabited, BEq

/-- How a byte string literal is written. -/
inductive BytesEnc where
  /-- `'text'`: the UTF-8 bytes of the text. -/
  | utf8
  /-- `h'00ff'` -/
  | hex
  /-- `b64'AP8'` -/
  | base64
  deriving Repr, Inhabited, BEq

/-- A literal. Each keeps its spelling so that the formatter can print it
back unchanged. -/
inductive Value where
  | int (i : Int) (src : String)
  /-- Only the spelling is kept: the resolver reads it as the nearest double
  (ADR 0005). -/
  | float (src : String)
  /-- `s` is the decoded text, `src` what is between the quotes. -/
  | text (s : String) (src : String)
  /-- `b` is the decoded bytes, `src` what is between the quotes. -/
  | bytes (enc : BytesEnc) (b : List UInt8) (src : String)
  deriving Repr, Inhabited, BEq

/-- An occurrence indicator as written. -/
inductive Occ where
  /-- `?` -/
  | opt
  /-- `+` -/
  | plus
  /-- `n*m`, either bound optional (`*` is `star none none`). -/
  | star (lo hi : Option Nat)
  deriving Repr, Inhabited, BEq

mutual
/-- `type`: a choice of one or more `type1`s, `a / b`. -/
inductive Type0 where
  | choice (alts : List Type1)

/-- `type1`: a `type2`, possibly a range or with a control operator. -/
inductive Type1 where
  | plain (t : Type2)
  /-- `lo .. hi` (inclusive) or `lo ... hi` (exclusive). -/
  | range (lo : Type2) (inclusive : Bool) (hi : Type2)
  /-- `t .op arg` -/
  | ctrl (t : Type2) (op : Name) (arg : Type2)

inductive Type2 where
  | value (v : Value) (pos : Pos)
  /-- A rule name, with generic arguments if any: `set<uint>`. -/
  | ref (n : Name) (args : List Type1)
  | paren (t : Type0)
  | map (g : Group0)
  | array (g : Group0)
  /-- `~name` -/
  | unwrap (n : Name) (args : List Type1)
  /-- `&(group)` -/
  | enum (g : Group0) (pos : Pos)
  /-- `&name` -/
  | enumRef (n : Name) (args : List Type1)
  /-- `#6.n(t)`, or `#6(t)` with no tag number. -/
  | tag (n : Option Nat) (t : Type0) (pos : Pos)
  /-- `#6.<num>(t)`: a tag whose number is a `num` (RFC 9682 §3.2). -/
  | tagOf (num t : Type0) (pos : Pos)
  /-- `#mt` or `#mt.ai`: a major type, with an additional information value. -/
  | major (mt : Nat) (ai : Option Nat) (pos : Pos)
  /-- `#`: any data item. -/
  | any (pos : Pos)

/-- `group`: a choice of one or more sequences of entries, `a, b // c`. -/
inductive Group0 where
  | choice (alts : List (List Item))

/-- A group entry, with the comments around it. -/
inductive Item where
  | mk (before : List String) (e : Entry) (after : List String)

inductive Entry where
  /-- `occ key type`, with the occurrence indicator and key optional. -/
  | member (occ : Option Occ) (key : Option MemberKey) (t : Type0)
  /-- `occ (group)` -/
  | group (occ : Option Occ) (g : Group0) (pos : Pos)

inductive MemberKey where
  /-- `t => `, or `t ^ =>` with a cut. -/
  | type (t : Type1) (cut : Bool)
  /-- `name: ` -/
  | bare (n : Name)
  /-- `0: ` or `"text": ` -/
  | value (v : Value) (pos : Pos)
end

deriving instance Repr, BEq for Type0, Type1, Type2, Group0, Item, Entry, MemberKey

instance : Inhabited Type0 := ⟨.choice []⟩
instance : Inhabited Group0 := ⟨.choice []⟩
instance : Inhabited Entry := ⟨.member none none default⟩

def Item.entry : Item → Entry
  | .mk _ e _ => e

/-- `=`, `/=` or `//=`. -/
inductive Assign where
  | eq
  /-- `/=`: add a type choice to a rule. -/
  | typeAlt
  /-- `//=`: add a group choice to a rule. -/
  | groupAlt
  deriving Repr, Inhabited, BEq

/-- The right-hand side of a rule. -/
inductive Body where
  | type (t : Type0)
  /-- A group entry, as in `name = (a, b)` or `name = * a`. -/
  | group (e : Entry)
  deriving Repr, Inhabited, BEq

structure Rule where
  name : Name
  /-- Generic parameters, as in `set<a>`. -/
  params : List Name
  assign : Assign
  body : Body
  /-- Comments on the lines before the rule. -/
  before : List String := []
  /-- Comments on the rule's last line, and indented ones just after it. -/
  after : List String := []
  /-- Whether the first of `after` is on the rule's last line. -/
  afterSameLine : Bool := true
  deriving Repr, Inhabited

structure File where
  rules : List Rule
  /-- Comments after the last rule. -/
  trailing : List String := []
  deriving Repr, Inhabited

/-! ## Small helpers used by later stages -/

/-- If the type is just a name, perhaps in parentheses, that name with its
arguments. -/
partial def Type0.asRef? : Type0 → Option (Name × List Type1)
  | .choice [.plain (.ref n args)] => some (n, args)
  | .choice [.plain (.paren t)] => t.asRef?
  | _ => none

def Type0.ofType2 (t : Type2) : Type0 := .choice [.plain t]

/-! ## The names a rule refers to -/

mutual
partial def Type0.refs : Type0 → List Name
  | .choice alts => alts.flatMap Type1.refs

partial def Type1.refs : Type1 → List Name
  | .plain t => t.refs
  | .range lo _ hi => lo.refs ++ hi.refs
  | .ctrl t _ arg => t.refs ++ arg.refs

partial def Type2.refs : Type2 → List Name
  | .ref n args | .unwrap n args | .enumRef n args => n :: args.flatMap Type1.refs
  | .paren t | .tag _ t _ => t.refs
  | .tagOf n t _ => n.refs ++ t.refs
  | .map g | .array g | .enum g _ => g.refs
  | .value .. | .major .. | .any _ => []

partial def Group0.refs : Group0 → List Name
  | .choice alts => alts.flatMap fun items => items.flatMap (·.entry.refs)

partial def Entry.refs : Entry → List Name
  | .member _ (some (.type k _)) t => k.refs ++ t.refs
  | .member _ _ t => t.refs
  | .group _ g _ => g.refs
end

/-- Every name used in the rule's body, including its generic parameters
and prelude names. -/
def Rule.refs (r : Rule) : List Name :=
  match r.body with
  | .type t => t.refs
  | .group e => e.refs

/-! ## Comparing what is written

Without positions and comments, two trees are equal (`==`) when they are
written alike, up to layout. Literals still compare by their spelling. -/

def Name.erase (n : Name) : Name := { str := n.str }

mutual
partial def Type0.erase : Type0 → Type0
  | .choice alts => .choice (alts.map Type1.erase)

partial def Type1.erase : Type1 → Type1
  | .plain t => .plain t.erase
  | .range lo incl hi => .range lo.erase incl hi.erase
  | .ctrl t op arg => .ctrl t.erase op.erase arg.erase

partial def Type2.erase : Type2 → Type2
  | .value v _ => .value v {}
  | .ref n args => .ref n.erase (args.map Type1.erase)
  | .paren t => .paren t.erase
  | .map g => .map g.erase
  | .array g => .array g.erase
  | .unwrap n args => .unwrap n.erase (args.map Type1.erase)
  | .enum g _ => .enum g.erase {}
  | .enumRef n args => .enumRef n.erase (args.map Type1.erase)
  | .tag n t _ => .tag n t.erase {}
  | .tagOf n t _ => .tagOf n.erase t.erase {}
  | .major mt ai _ => .major mt ai {}
  | .any _ => .any {}

partial def Group0.erase : Group0 → Group0
  | .choice alts => .choice (alts.map (·.map fun i => .mk [] i.entry.erase []))

partial def Entry.erase : Entry → Entry
  | .member o k t => .member o (k.map MemberKey.erase) t.erase
  | .group o g _ => .group o g.erase {}

partial def MemberKey.erase : MemberKey → MemberKey
  | .type t cut => .type t.erase cut
  | .bare n => .bare n.erase
  | .value v _ => .value v {}
end

def Body.erase : Body → Body
  | .type t => .type t.erase
  | .group e => .group e.erase

end Cwtch.Surface
