import Cwtch.Regex
import Cwtch.CBOR.Float
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# The core CDDL fragment

A schema is a list of named rules; each rule is a type or a group. This is the
*resolved* form: references are plain names. The `cddl` command (see
`Cwtch.Syntax`) elaborates surface syntax to it and checks that every name
points to a rule of the right kind.

Generic rules (`set<a> = [* a]`) keep their parameters: inside the body,
parameter `i` is `Ty.param i`, and a reference carries its arguments, which
are substituted when the reference is unfolded (`Ty.subst`). Arguments are
types, as in RFC 8610.

Unwrapping (`~`), choices from groups (`&`) and group arguments to generic
rules are handled by the resolver, so the core doesn't have them.
-/

namespace Cwtch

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
end Occ

/-- An ordering control: `.lt`, `.le`, `.gt` or `.ge` (RFC 8610 §3.8.6). `.eq`
and `.ne` are `Ty.eqVal` and `Ty.neVal`. -/
inductive CmpOp where
  | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- The control's name, without the dot. -/
def CmpOp.name : CmpOp → String
  | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

/-- Whether a number that compares with the controller as `o` satisfies the
comparison. -/
def CmpOp.holds : CmpOp → Ordering → Bool
  | .lt, o => o == .lt
  | .le, o => o != .gt
  | .gt, o => o == .gt
  | .ge, o => o != .lt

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
  /-- A range whose bounds are generic parameters (`0 .. d`): it matches once
  they are replaced by integer literals; `inclusive` is false for `...`. -/
  | rangeOf (lo hi : Ty) (inclusive : Bool)
  /-- What `.size (lo .. hi)` adds to a type, and `.size n` as `sizeIn n n` (RFC
  8610 §3.8.1). For a byte or text string, its length in bytes is between
  `lo` and `hi`, so `.size n` means exactly `n` bytes. For a `uint`, it fits
  in some number of bytes between `lo` and `hi`, which means at most `hi`
  bytes: `uint .size n` is `0 ... 256^n`. -/
  | sizeIn (lo hi : Nat)
  /-- What `.cbor inner` adds to a type: a byte string holding a CBOR-encoded
  item matching `inner`. With `seq`, what `.cborseq inner` adds: it holds a
  sequence of items, which as an array match `inner`. -/
  | cborOf (inner : Ty) (seq : Bool)
  /-- A reference to a type rule, with arguments if the rule is generic. -/
  | ref (name : String) (args : List Ty)
  /-- The `i`th parameter of the generic rule this type appears in. -/
  | param (i : Nat)
  /-- Type choice, `a / b`. -/
  | alt (a b : Ty)
  | array (g : Group)
  | map (g : Group)
  /-- A tag whose number matches `num`, holding a `t`: `#6.n(t)` (as `Ty.tag`),
  `#6(t)` (any number) and RFC 9682's `#6.<num>(t)`. `num` is a primitive
  type, matched against the number as a `uint`. -/
  | tagIn (num t : Ty)
  /-- `a .and b` (and `a .within b`): both (RFC 8610 §3.8.5). -/
  | and (a b : Ty)
  /-- A number (integer or float) compared, by value, with `n`: what `.lt n`
  and friends add to a type. NaN satisfies none of them. -/

  | cmp (op : CmpOp) (n : Num)
  /-- A float whose value a float of width `w` can hold exactly, however it was
  encoded (`float16`, `float32`, `float64`; RFC 8610 §2.2.3). -/
  | floatW (w : FloatWidth)
  /-- A float whose value is `n`: a float literal such as `1.5`, as the double
  nearest to it (ADR 0005). -/
  | floatLit (n : Num)
  /-- A float in `lo .. hi`, or `lo ... hi` (not `inclusive`). -/
  | rangeF (lo hi : Num) (inclusive : Bool)
  /-- Anything not equal to `c`, as `.eq` compares: what `.ne c` adds to a type.
  -/
  | neVal (c : CBOR)
  /-- Text matching a regular expression, as `.regexp` adds to a type (RFC 8610
  §3.8.3). `pattern` is the expression as written, for messages. -/
  | regexp (pattern : String) (r : Regex.Compiled)
  /-- What `.bits ctl` adds to a type: a uint or byte string whose set bits are
  all numbered by `ctl` (RFC 8610 §3.8.2). -/
  | bitsOf (ctl : Ty)

/-- CDDL groups: each denotes a set of sequences (in arrays) or of entry
collections (in maps). -/
inductive Group where
  | empty
  /-- `o t`: an entry with no key. It matches array items, and no map member. -/
  | entry (o : Occ) (t : Ty)
  /-- `o k => v`, `o k ^ => v` (with a cut), or `o lit: v` for a literal key
  (which has a cut too, RFC 8610 §3.5.4). A bareword key, `label: v`, is the
  text `"label"` with a cut. In an array, only `v` counts. -/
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

/-- `#6.n(t)`: tag `n` holding a `t`. -/
@[match_pattern] abbrev Ty.tag (n : Nat) (t : Ty) : Ty := .tagIn (.intLit (Int.ofNat n)) t

/-- `lo .. hi`, inclusive, over integers: a range whose bounds are literals. -/
@[match_pattern] abbrev Ty.range (lo hi : Int) : Ty := .rangeOf (.intLit lo) (.intLit hi) true

/-! A control adds a condition to its target, as `.and`: these name the pairs. -/

/-- `t .size (lo .. hi)` -/
@[match_pattern] abbrev Ty.size (t : Ty) (lo hi : Nat) : Ty := .and t (.sizeIn lo hi)
/-- `base .cbor inner`, or `base .cborseq inner` with `seq`. -/
@[match_pattern] abbrev Ty.cbor (base inner : Ty) (seq : Bool) : Ty := .and base (.cborOf inner seq)
/-- `t .bits ctl` -/
@[match_pattern] abbrev Ty.bits (t ctl : Ty) : Ty := .and t (.bitsOf ctl)

/-! ## Substitution -/

mutual
/-- The types that are matched without looking inside the item. -/
def Ty.isPrim : Ty → Bool
  | .any | .nothing _ | .eqVal _ | .simpleIn .. | .uint | .nint | .tstr | .bstr | .bool | .null | .undefined
  | .intLit _ | .textLit _ | .bytesLit _ | .boolLit _ | .rangeOf _ _ _
  | .sizeIn _ _ | .cmp _ _ | .neVal _ | .regexp _ _ | .floatW _ | .floatLit _ | .rangeF _ _ _ => true
  | _ => false

/-- Replace each `param i` by the `i`th argument. A parameter with no
argument stays as it is (and then matches nothing). -/
def Ty.subst (σ : List Ty) : Ty → Ty
  | .param i => σ.getD i (.param i)
  | .ref n args => .ref n (Ty.substList σ args)
  | .alt a b => .alt (a.subst σ) (b.subst σ)
  | .rangeOf lo hi incl => .rangeOf (lo.subst σ) (hi.subst σ) incl
  | .cborOf i seq => .cborOf (i.subst σ) seq
  | .array g => .array (g.subst σ)
  | .map g => .map (g.subst σ)
  | .tagIn num t => .tagIn (num.subst σ) (t.subst σ)
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .bitsOf c => .bitsOf (c.subst σ)
  | t => t

def Ty.substList (σ : List Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => t.subst σ :: Ty.substList σ ts

def Group.subst (σ : List Ty) : Group → Group
  | .entry o t => .entry o (t.subst σ)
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

/-! ## Recursive rules

The remembering checker (`Cwtch.Validator.Memo`, ADR 0012) remembers checks
of the types that lead to a cycle of references; a schema works them out once,
when it is made. -/

mutual
/-- The names of the rules `t` refers to, without unfolding them, on the front
of `acc`. -/
def Ty.refs : Ty → List String → List String
  | .ref n args, acc => Ty.refsList args (n :: acc)
  | .rangeOf a b _, acc | .alt a b, acc | .tagIn a b, acc | .and a b, acc =>
    Ty.refs b (Ty.refs a acc)
  | .cborOf a _, acc | .bitsOf a, acc => Ty.refs a acc
  | .array g, acc | .map g, acc => Group.refs g acc
  | _, acc => acc

def Ty.refsList : List Ty → List String → List String
  | [], acc => acc
  | t :: ts, acc => Ty.refsList ts (Ty.refs t acc)

def Group.refs : Group → List String → List String
  | .entry _ t, acc => Ty.refs t acc
  | .kv _ k v _, acc => Ty.refs v (Ty.refs k acc)
  | .seq a b, acc | .alt a b, acc => Group.refs b (Group.refs a acc)
  | .ref n args, acc => Ty.refsList args (n :: acc)
  | .rep _ g, acc => Group.refs g acc
  | .empty, acc => acc
end

def Rule.refs : Rule → List String
  | .type _ t => t.refs []
  | .group _ g => g.refs []

/-- The rules by name; the first of two with the same name wins, as in
`Schema.lookup`. -/
def ruleIndex (rules : List (String × Rule)) : Std.HashMap String Rule :=
  rules.foldr (fun p m => m.insert p.1 p.2) ∅

/-- The rules that lead to a cycle of references (type and group rules alike):
those on a cycle, and those that refer to one of them. The others are peeled
off from the leaves: a rule is safe once every rule it refers to is. Of two
rules with the same name, the first counts, as in `Schema.lookup`. -/
def recNames (rules : List (String × Rule)) : Std.HashSet String := Id.run do
  let index := ruleIndex rules
  let mut count : Std.HashMap String Nat := {}
  let mut users : Std.HashMap String (List String) := {}
  for (n, r) in index.toList do
    let used := r.refs.filter index.contains
    count := count.insert n used.length
    for m in used do
      users := users.insert m (n :: users.getD m [])
  let mut queue : List String := index.toList.filterMap fun (n, _) =>
    if count.getD n 0 == 0 then some n else none
  let mut safe : Std.HashSet String := {}
  -- Each rule joins the queue once, when the last rule it refers to is safe.
  for _ in [0:index.size] do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      safe := safe.insert m
      for n in users.getD m [] do
        let k := count.getD n 0 - 1
        count := count.insert n k
        if k == 0 then queue := n :: queue
  let mut r : Std.HashSet String := {}
  for (n, _) in index.toList do
    if !safe.contains n then r := r.insert n
  return r

/-- Whether `t` refers to a rule in `R`, directly or in arguments. -/
def Ty.reaches (R : Std.HashSet String) (t : Ty) : Bool := (t.refs []).any R.contains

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
  /-- The rules that lead to a cycle of references (`recNames`), worked out
  once, when the schema is made. Only the speed of validation depends on it. -/
  recursive : Std.HashSet String := recNames rules
  /-- The rules by name (`ruleIndex`), built once, when the schema is made: the
  validator looks rules up in it. -/
  index : Std.HashMap String Rule := ruleIndex rules
  /-- `index` is the index of `rules`, so looking a rule up in it is `lookup`.
  It holds by `rfl` wherever a schema is made with the default `index`. -/
  index_eq : index = ruleIndex rules := by rfl
  deriving Repr

namespace Schema

def lookup (S : Schema) (n : String) : Option Rule := S.rules.lookup n

/-- The body of type rule `n`, instantiated with `args` (a rule that isn't
generic is used as it is, without copying it). -/
def type? (S : Schema) (n : String) (args : List Ty) : Option Ty :=
  match S.lookup n with
  | some (.type _ t) => some (if args.isEmpty then t else t.subst args)
  | _ => none

/-- The body of group rule `n`, instantiated with `args`. -/
def group? (S : Schema) (n : String) (args : List Ty) : Option Group :=
  match S.lookup n with
  | some (.group _ g) => some (if args.isEmpty then g else g.subst args)
  | _ => none

end Schema
end Cwtch
