import Lean
import Cwytch.Parse
import Cwytch.Resolve
import Cwytch.Syntax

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

Lake doesn't know that the Lean file depends on the `.cddl` file, so after
changing only the `.cddl` file, touch the Lean file to have it read again.
-/

namespace Cwytch.Syntax

open Lean Elab Command

deriving instance ToExpr for Occ
deriving instance ToExpr for Ty, Group
deriving instance ToExpr for Rule
deriving instance ToExpr for NamedRule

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
  let r := Resolve.resolve rules
  -- Report problems at the command, each with its place in the file.
  let at_ := paths[0]!
  for d in r.problems do
    if d.unsupported then logWarningAt at_ m!"{d}" else logErrorAt at_ m!"{d}"
  let usable := r.usable
  let skipped := r.order.filter fun n =>
    !usable.contains n && (r.rule? n matches some (.ok _))
  unless skipped.isEmpty do
    logWarningAt at_ m!"left out, as they use rules that can't be used: {", ".intercalate skipped.toList}"
  -- A constant for each usable rule.
  let ns := (← getCurrNamespace) ++ blockName.getId
  let declOf (n : String) : Name := ns ++ Name.mkSimple n
  let mut decls : Array Name := #[]
  for n in r.order do
    unless usable.contains n do continue
    let some (.ok (rule, deps)) := r.rule? n | continue
    let decl := declOf n
    let value : NamedRule := { name := n, rule }
    liftTermElabM do
      addAndCompile (.defnDecl {
        name := decl, levelParams := [], type := mkConst ``NamedRule, value := toExpr value,
        hints := .abbrev, safety := .safe })
    if let some i := r.infos[n]? then
      addDocStringCore decl s!"The CDDL rule `{n}`, from {i.pos}."
    let (kind, arity, int?) := match rule with
      | .type a (.intLit i) => (RuleKind.type, a, if a == 0 then some i else none)
      | .type a _ => (.type, a, none)
      | .group a _ => (.group, a, none)
    modifyEnv (cddlRuleExt.addEntry · {
      decl, cddlName := n, kind, arity, int?, deps := deps.map declOf })
    decls := decls.push decl
  -- The schema, if the first rule can be its root.
  match r.firstRule? with
  | some first =>
    if decls[0]? == some (declOf first) then
      schemaDef doc blockName (← collect decls)
    else
      logWarningAt blockName m!"no schema {blockName.getId} is defined, since its first rule {first} can't be used; use cddl_schema to make one from another rule"
  | none => logWarningAt blockName "these files have no rules"

end Cwytch.Syntax
