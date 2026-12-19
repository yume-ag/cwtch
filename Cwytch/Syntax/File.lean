import Lean
import Cwytch.Parse
import Cwytch.Resolve
import Cwytch.Syntax.Elab

/-!
# Reading `.cddl` files while Lean compiles

```
cddl_file conway "conway.cddl"
```

reads `conway.cddl` (relative to the Lean file), and, like a `cddl` block,
makes a constant per rule (`conway.transaction_body`, or `conway.«$hash32»`
for names that aren't Lean identifiers) and a schema `conway` rooted at the
first rule. A schema split over several files is read as one:
`cddl_file conway "crypto.cddl" "conway.cddl"`.

The rules are recorded like those of `cddl` blocks, so `cddl_schema` can
collect a schema from any of them, and a later `cddl` block can use them by
name (after `open conway`, for names that are Lean identifiers).

Errors in the file are errors here. Rules that use what the core can't
express yet are left out with a warning, as are the rules that depend on
them.

Lake doesn't know that the Lean file depends on the `.cddl` file, and it
rebuilds a module only when its source changes (touching it isn't enough). After
changing only the `.cddl` file, check the Lean file directly with
`lake env lean File.lean`, or change the Lean file.
-/

namespace Cwytch.Syntax

open Lean Elab Command

/-- Read CDDL files into a schema: a constant per rule, and a schema named
after the block holding them all, rooted at the first rule. Paths are
relative to this Lean file. -/
syntax (name := cddlFileCmd) (docComment)? "cddl_file " ident (ppSpace str)+ : command

@[command_elab cddlFileCmd] def elabCddlFile : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let blockName : Ident := ⟨stx[2]⟩
  let paths : Array (TSyntax `str) := stx[3].getArgs.map (⟨·⟩)
  let srcDir := (System.FilePath.mk (← getFileName)).parent.getD "."
  -- Read and parse every file.
  let mut rules : List Surface.Rule := []
  for p in paths do
    let path := srcDir / p.getString
    let contents ← match ← (IO.FS.readFile path).toBaseIO with
      | .ok s => pure s
      | .error e => throwErrorAt p "can't read {path}: {e}"
    match Parse.parseFile contents p.getString with
    | .ok f => rules := rules ++ f.rules
    | .error e => throwErrorAt p "{e}"
  -- Problems are reported at the first path, each with its place in the file.
  defineRules doc blockName rules {
    ref := paths[0]!, strict := false, showPos := true
    docOf := fun r => some s!"The CDDL rule `{r.name.str}`, from {r.name.pos}." }

end Cwytch.Syntax
