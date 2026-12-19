/-!
# The core CDDL fragment

A schema is a list of named rules; each rule is a type or a group. This is the
*resolved* form: references are plain names. The `cddl` command (see
`Cwytch.Syntax`) elaborates surface syntax to it and checks that every name
points to a rule of the right kind.

Left out for now: generics, sockets (`$name /=`), control operators other than
`.size`, floats, occurrence indicators on parenthesised groups, and unwrapping
(`~`).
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

mutual
/-- CDDL types: each denotes a set of CBOR data items. -/
inductive Ty where
  | any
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
  | boolLit (b : Bool)
  /-- `lo .. hi`, inclusive, over integers. -/
  | range (lo hi : Int)
  /-- `t .size (lo .. hi)`: byte or text length, or for `uint` the value
  fits in that many bytes (`.size n` is `.size (0 .. n)` for `uint`). -/
  | size (t : Ty) (lo hi : Nat)
  /-- A reference to a type rule. -/
  | ref (name : String)
  /-- Type choice, `a / b`. -/
  | alt (a b : Ty)
  | array (g : Group)
  | map (g : Group)
  /-- `#6.n(t)` -/
  | tag (n : Nat) (t : Ty)

/-- CDDL groups: each denotes a set of sequences (in arrays) or of entry
collections (in maps). -/
inductive Group where
  | empty
  /-- `o label: t`, or `o t` with no label. In an array the label is only a
  comment; in a map, `label: t` means the key is the text `label`. -/
  | entry (o : Occ) (label : Option String) (t : Ty)
  /-- `o k => v`, or `o lit: v` for a literal key. -/
  | kv (o : Occ) (k v : Ty)
  /-- Sequence, `a, b`. -/
  | seq (a b : Group)
  /-- Group choice, `a // b`. -/
  | alt (a b : Group)
  /-- A reference to a group rule. -/
  | ref (name : String)
end

deriving instance Repr for Ty, Group

inductive Rule where
  | type (t : Ty)
  | group (g : Group)
  deriving Repr

structure Schema where
  rules : List (String × Rule)
  /-- The rule that top-level data must match: by convention the first. -/
  root : String
  deriving Repr

namespace Schema

def lookup (S : Schema) (n : String) : Option Rule := S.rules.lookup n

def type? (S : Schema) (n : String) : Option Ty :=
  match S.lookup n with | some (.type t) => some t | _ => none

def group? (S : Schema) (n : String) : Option Group :=
  match S.lookup n with | some (.group g) => some g | _ => none

end Schema
end Cwytch
