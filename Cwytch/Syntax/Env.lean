import Lean

/-!
# Rules known to the `cddl` command

Each rule a `cddl` block defines is recorded here, keyed by the Lean constant
that holds it, so that later blocks (in this file or any file importing it)
can refer to it, and so that a schema can be collected from its rules.
-/

namespace Cwytch.Syntax
open Lean

inductive RuleKind where
  | type
  | group
  deriving Inhabited, BEq, Repr

structure RuleInfo where
  /-- The Lean constant holding the `Cwytch.NamedRule`. -/
  decl : Name
  /-- The rule's name in CDDL, which is what references in the AST use. -/
  cddlName : String
  kind : RuleKind
  arity : Nat
  /-- The rule's value, if its body is an integer literal (for range bounds). -/
  int? : Option Int := none
  /-- The constants of the rules this one refers to. -/
  deps : Array Name := #[]
  deriving Inhabited, Repr

initialize cddlRuleExt : SimplePersistentEnvExtension RuleInfo (NameMap RuleInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m i => m.insert i.decl i
    addImportedFn := fun ass =>
      ass.foldl (fun m as => as.foldl (fun m i => m.insert i.decl i) m) {}
  }

def getRuleInfo? (env : Environment) (n : Name) : Option RuleInfo :=
  (cddlRuleExt.getState env).find? n

end Cwytch.Syntax
