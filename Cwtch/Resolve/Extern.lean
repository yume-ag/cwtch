/-!
# Rules defined elsewhere

What the resolver needs to know about a rule it doesn't lower itself, such as
one from another `cddl` block. This module imports nothing, so that the
environment extension of `Cwtch.Syntax.Env`, which records such rules, can
store them without depending on the rest of the library.
-/

namespace Cwtch.Resolve

/-- Whether a rule is a type or a group. -/
inductive Kind where
  | type
  | group
  deriving Repr, Inhabited, BEq

instance : ToString Kind := ⟨fun | .type => "type" | .group => "group"⟩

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

end Cwtch.Resolve
