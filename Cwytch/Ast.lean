import Cwytch.Regex
import Cwytch.CBOR.Float

/-!
# The core CDDL fragment

A schema is a list of named rules; each rule is a type or a group. This is the
*resolved* form: references are plain names. The `cddl` command (see
`Cwytch.Syntax`) elaborates surface syntax to it and checks that every name
points to a rule of the right kind.

Generic rules (`set<a> = [* a]`) keep their parameters: inside the body,
parameter `i` is `Ty.param i`, and a reference carries its arguments, which
are substituted when the reference is unfolded (`Ty.subst`). Arguments are
types, as in RFC 8610.

Unwrapping (`~`), choices from groups (`&`) and group arguments to generic
rules are handled by the resolver, so the core doesn't have them.
-/

namespace Cwytch

/-- An occurrence indicator: between `lo` and `hi` repetitions (`none` = unbounded). -/
structure Occ where
  lo : Nat
  hi : Option Nat
  deriving Repr, DecidableEq, Inhabited

namespace Occ
def one : Occ := ⟨1, some 1⟩
/-- `?` -/
def opt : Occ := ⟨0, some 1⟩
/-- `*` -/
def many : Occ := ⟨0, none⟩
/-- `+` -/
def some1 : Occ := ⟨1, none⟩

/-- Does `k` repetitions satisfy the indicator? -/
def allows (o : Occ) (k : Nat) : Bool :=
  o.lo ≤ k && match o.hi with | some h => k ≤ h | none => true
end Occ

/-- A comparison of `.lt`, `.le`, `.gt`, `.ge`, `.eq` or `.ne` (RFC 8610 §3.8.6). -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

/-- Whether a number that compares with the controller as `o` satisfies the
comparison. -/
def CmpOp.holds : CmpOp → Ordering → Bool
  | .lt, o => o == .lt
  | .le, o => o != .gt
  | .gt, o => o == .gt
  | .ge, o => o != .lt
  | .eq, o => o == .eq
  | .ne, o => o != .eq

mutual
/-- CDDL types: each denotes a set of CBOR data items. -/
inductive Ty where
  | any
  /-- A value equal to `c`, as `.eq` compares (RFC 8610 §3.8.6): numbers by value,
  and inside arrays, maps and tags also by kind (integer or float). -/
  | eqVal (c : CBOR)
  /-- A simple value numbered `lo` to `hi`: `#7.n`, and `#7.24` for 32 to 255.
  `false`, `true`, `null` and `undefined` are 20 to 23. -/
  | simpleIn (lo hi : Nat)
  /-- Matches nothing: an empty choice, such as a socket with nothing plugged in
  (RFC 8610 §3.9) or `&()`. `name` is what it stands for, for explanations. -/
  | nothing (name : String)
  | uint
  | nint
  | tstr
  | bstr
  | bool
  | null
  | undefined
  /-- An integer literal, such as `10` or `-1`. -/
  | intLit (i : Int)
  | textLit (s : String)
  /-- A byte string literal, such as `h'00ff'`. -/
  | bytesLit (b : List UInt8)
  | boolLit (b : Bool)
  /-- `lo .. hi`, inclusive, over integers. -/
  | range (lo hi : Int)
  /-- A range whose bounds are generic parameters (`0 .. d`): it matches once
  they are replaced by integer literals; `inclusive` is false for `...`. -/
  | rangeOf (lo hi : Ty) (inclusive : Bool)
  /-- `t .size (lo .. hi)`, and `t .size n` as `size t n n` (RFC 8610
  §3.8.1). For a byte or text string, its length in bytes is between `lo`
  and `hi`, so `.size n` means exactly `n` bytes. For a `uint`, it fits in
  some number of bytes between `lo` and `hi`, which means at most `hi`
  bytes: `uint .size n` is `0 ... 256^n`. -/
  | size (t : Ty) (lo hi : Nat)
  /-- `base .cbor inner`: a byte string matching `base` that holds a CBOR-encoded
  item matching `inner`. With `seq`, `base .cborseq inner`: it holds a
  sequence of items, which as an array match `inner`. -/
  | cbor (base inner : Ty) (seq : Bool)
  /-- A reference to a type rule, with arguments if the rule is generic. -/
  | ref (name : String) (args : List Ty)
  /-- The `i`th parameter of the generic rule this type appears in. -/
  | param (i : Nat)
  /-- Type choice, `a / b`. -/
  | alt (a b : Ty)
  | array (g : Group)
  | map (g : Group)
  /-- `#6.n(t)` -/
  | tag (n : Nat) (t : Ty)
  /-- A tag whose number matches `num`, holding a `t`: `#6(t)` (any number) and
  RFC 9682's `#6.<num>(t)`. `num` is a primitive type, matched against the
  number as a `uint`. -/
  | tagIn (num t : Ty)
  /-- `a .and b` (and `a .within b`): both (RFC 8610 §3.8.5). -/
  | and (a b : Ty)
  /-- A number (integer or float) compared, by value, with `n`: what `.lt n`
  and friends add to a type. NaN satisfies only `.ne`. -/
  | cmp (op : CmpOp) (n : Num)
  /-- A float whose value a float of width `w` can hold exactly, however it was
  encoded (`float16`, `float32`, `float64`; RFC 8610 §2.2.3). -/
  | floatW (w : FloatWidth)
  /-- A float whose value is `n`: a float literal such as `1.5`, as the double
  nearest to it (ADR 0005). -/
  | floatLit (n : Num)
  /-- A float in `lo .. hi`, or `lo ... hi` (not `inclusive`). -/
  | rangeF (lo hi : Num) (inclusive : Bool)
  /-- Anything but the literal `t`: what `.ne t` adds to a type, for a text,
  byte string or boolean literal. -/
  | notLit (t : Ty)
  /-- Text matching a regular expression, as `.regexp` adds to a type (RFC 8610
  §3.8.3). `pattern` is the expression as written, for messages. -/
  | regexp (pattern : String) (r : Regex)
  /-- `t .bits ctl`: a uint or byte string whose set bits are all numbered by
  `ctl` (RFC 8610 §3.8.2). -/
  | bits (t ctl : Ty)

/-- CDDL groups: each denotes a set of sequences (in arrays) or of entry
collections (in maps). -/
inductive Group where
  | empty
  /-- `o label: t`, or `o t` with no label. In an array the label is only a
  comment; in a map, `label: t` means the key is the text `label`. -/
  | entry (o : Occ) (label : Option String) (t : Ty)
  /-- `o k => v`, `o k ^ => v` (with a cut), or `o lit: v` for a literal key
  (which has a cut too, RFC 8610 §3.5.4). In an array, only `v` counts. -/
  | kv (o : Occ) (k v : Ty) (cut : Bool)
  /-- Sequence, `a, b`. -/
  | seq (a b : Group)
  /-- Group choice, `a // b`. -/
  | alt (a b : Group)
  /-- A reference to a group rule, with arguments if the rule is generic. -/
  | ref (name : String) (args : List Ty)
  /-- `o (g)`: the group `g`, repeated (RFC 8610 §3.2, on a group). -/
  | rep (o : Occ) (g : Group)
end

deriving instance Repr for Ty, Group

/-! ## Substitution -/

mutual
/-- Replace each `param i` by the `i`th argument. A parameter with no
argument stays as it is (and then matches nothing). -/
def Ty.subst (σ : List Ty) : Ty → Ty
  | .param i => σ.getD i (.param i)
  | .ref n args => .ref n (Ty.substList σ args)
  | .alt a b => .alt (a.subst σ) (b.subst σ)
  | .size t lo hi => .size (t.subst σ) lo hi
  | .rangeOf lo hi incl => .rangeOf (lo.subst σ) (hi.subst σ) incl
  | .cbor b i seq => .cbor (b.subst σ) (i.subst σ) seq
  | .array g => .array (g.subst σ)
  | .map g => .map (g.subst σ)
  | .tag n t => .tag n (t.subst σ)
  | .tagIn num t => .tagIn num (t.subst σ)
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .bits t c => .bits (t.subst σ) (c.subst σ)
  | t => t

def Ty.substList (σ : List Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => t.subst σ :: Ty.substList σ ts

def Group.subst (σ : List Ty) : Group → Group
  | .entry o l t => .entry o l (t.subst σ)
  | .kv o k v cut => .kv o (k.subst σ) (v.subst σ) cut
  | .seq a b => .seq (a.subst σ) (b.subst σ)
  | .alt a b => .alt (a.subst σ) (b.subst σ)
  | .ref n args => .ref n (Ty.substList σ args)
  | .rep o g => .rep o (g.subst σ)
  | .empty => .empty
end

/-- A rule, with the number of parameters it takes (0 unless generic). -/
inductive Rule where
  | type (arity : Nat) (t : Ty)
  | group (arity : Nat) (g : Group)
  deriving Repr

/-- A rule with its CDDL name. The `cddl` command makes one Lean constant of
this type per rule, so rules can be shared through Lean's imports and
namespaces. -/
structure NamedRule where
  name : String
  rule : Rule
  deriving Repr

def NamedRule.toPair (r : NamedRule) : String × Rule := (r.name, r.rule)

structure Schema where
  rules : List (String × Rule)
  /-- The rule that top-level data must match: by convention the first. -/
  root : String
  deriving Repr

namespace Schema

def lookup (S : Schema) (n : String) : Option Rule := S.rules.lookup n

/-- The body of type rule `n`, instantiated with `args`. -/
def type? (S : Schema) (n : String) (args : List Ty) : Option Ty :=
  match S.lookup n with | some (.type _ t) => some (t.subst args) | _ => none

/-- The body of group rule `n`, instantiated with `args`. -/
def group? (S : Schema) (n : String) (args : List Ty) : Option Group :=
  match S.lookup n with | some (.group _ g) => some (g.subst args) | _ => none

end Schema
end Cwytch
