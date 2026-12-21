import Lean
import Cwtch.Resolve.Extern

/-!
# Rules known to the `cddl` command

Each rule a `cddl` block defines is recorded here, keyed by the Lean constant
that holds it, so that later blocks (in this file or any file importing it)
can refer to it, and so that a schema can be collected from its rules.
-/

namespace Cwtch.Syntax
open Lean

/-- A rule a `cddl` block or `cddl_file` defined: what the resolver needs to
refer to it, and where it is. -/
structure RuleInfo extends Resolve.Extern where
  /-- The Lean constant holding the `Cwtch.NamedRule`. -/
  decl : Name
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

end Cwtch.Syntax
