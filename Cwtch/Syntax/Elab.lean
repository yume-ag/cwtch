import Lean
import Cwtch.Parse
import Cwtch.Resolve
import Cwtch.Syntax.Env

/-!
# Turning CDDL rules into Lean constants

What `cddl` blocks and `cddl_file` have in common. Given rules parsed by
`Cwtch.Parse`, `defineRules`:

1. looks up, through Lean's name resolution (namespaces, `open`, dotted
   names such as `Extra.set`), each name that isn't one of these rules, and
   passes the CDDL rules it finds to the resolver as external rules;
2. resolves the rules (`Cwtch.Resolve`), and reports the problems;
3. makes a constant `N.r : Cwtch.NamedRule` for each rule that can be used,
   recorded in `cddlRuleExt` so later blocks and `cddl_schema` can use it;
4. makes the schema `N`, rooted at the first rule.
-/

namespace Cwtch.Syntax

open Lean Elab Command

deriving instance ToExpr for Occ
deriving instance ToExpr for CmpOp
deriving instance ToExpr for FloatWidth
deriving instance ToExpr for Num
deriving instance ToExpr for CBOR
deriving instance ToExpr for CharClass
deriving instance ToExpr for Regex

/-- A compiled expression is written as the expression: its NFA is built again
from it. -/
instance : ToExpr Regex.Compiled where
  toExpr c := mkApp (mkConst ``Regex.Compiled.ofRegex) (toExpr c.regex)
  toTypeExpr := mkConst ``Regex.Compiled
deriving instance ToExpr for Ty, Group
deriving instance ToExpr for Rule
deriving instance ToExpr for NamedRule

/-- Find a rule defined by an earlier `cddl` block or file, through Lean's
name resolution (so namespaces and `open` apply). -/
def resolveImported (x : Ident) : CommandElabM (Option RuleInfo) := do
  let env ← getEnv
  let cands ← try liftCoreM (realizeGlobalConstWithInfos x) catch _ => pure []
  return cands.findSome? (getRuleInfo? env)

/-- The rule a CDDL name refers to among the CDDL rules Lean knows about.
`Extra.set` is tried as one name and as `Extra` then `set`; names such as
`kes-period` are single components. -/
def lookupRule (n : String) : CommandElabM (Option RuleInfo) := do
  let env ← getEnv
  let dotted := (n.splitOn ".").foldl (fun acc s => if s.isEmpty then acc else acc.str s) .anonymous
  for cand in [Name.mkSimple n, dotted] do
    for (decl, fields) in ← resolveGlobalName cand do
      if fields.isEmpty then
        if let some info := getRuleInfo? env decl then return some info
  return none

/-- Every rule reachable from `roots`, each once, in the order found. -/
def collect (roots : Array Name) : CommandElabM (Array RuleInfo) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out : Array RuleInfo := #[]
  -- Breadth first: `todo` is a queue, of the names from `next` on.
  let mut todo := roots
  let mut next := 0
  let mut byName : Std.HashMap String Name := {}
  while h : next < todo.size do
    let d := todo[next]
    next := next + 1
    if seen.contains d then continue
    seen := seen.insert d
    let some info := getRuleInfo? env d | throwError "{d} is not a CDDL rule"
    if let some other := byName[info.cddlName]? then
      throwError "two different rules are both called {info.cddlName} in CDDL: {other} and {d}"
    byName := byName.insert info.cddlName d
    out := out.push info
    todo := todo ++ info.deps
  return out

def schemaDef (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) (name : Ident)
    (rules : Array RuleInfo) : CommandElabM Unit := do
  let some root := rules[0]? | throwError "empty schema"
  let entries ← rules.mapM fun i => `(($(mkIdent i.decl) : Cwtch.NamedRule).toPair)
  elabCommand (← `($[$doc:docComment]? def $name : Cwtch.Schema :=
    { rules := [$entries,*], root := $(quote root.cddlName) }))

/-- Where the rules come from, and how to report problems in them. -/
structure Source where
  /-- The syntax spanning the token at a position in the CDDL text, if the
  text is in this Lean file. -/
  syntaxAt : Surface.Pos → Option Syntax := fun _ => none
  /-- Where to report problems that `syntaxAt` can't place. -/
  ref : Syntax
  /-- Whether what the core can't express yet is an error (in a block) or a
  warning, with the rules involved left out (in a file). -/
  strict : Bool
  /-- Whether messages give the position in the CDDL text (for files). -/
  showPos : Bool
  /-- The docstring of each rule's constant. -/
  docOf : Surface.Rule → Option String := fun _ => none

/-- Define the constants and the schema `blockName` for `rules`. -/
def defineRules (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) (blockName : Ident)
    (rules : List Surface.Rule) (src : Source) : CommandElabM Unit := do
  let ns := (← getCurrNamespace) ++ blockName.getId
  let declOf (n : String) : Name := ns ++ Name.mkSimple n
  let locals : Std.HashSet String := rules.foldl (·.insert ·.name.str) {}
  -- Names that aren't these rules may be rules Lean knows about.
  let mut extern : Std.HashMap String Resolve.Extern := {}
  let mut externDecl : Std.HashMap String Name := {}
  let mut tried : Std.HashSet String := {}
  for r in rules do
    for n in r.refs do
      if locals.contains n.str || tried.contains n.str then continue
      tried := tried.insert n.str
      if let some info ← lookupRule n.str then
        extern := extern.insert n.str info.toExtern
        externDecl := externDecl.insert n.str info.decl
  let r := Resolve.resolve rules extern
  -- Report the problems.
  for d in r.problems do
    let msg := if src.showPos then toString d
      else if d.unsupported then s!"not supported yet: {d.msg}" else d.msg
    let at_ := (src.syntaxAt d.pos).getD src.ref
    if d.unsupported && !src.strict then logWarningAt at_ msg else logErrorAt at_ msg
  let usable := r.usable
  unless src.strict do
    let skipped := r.order.filter fun n => !usable.contains n && (r.rule? n matches some (.ok _))
    unless skipped.isEmpty do
      logWarningAt src.ref m!"left out, as they use rules that can't be used: {", ".intercalate skipped.toList}"
  -- A constant for each usable rule.
  let depDecl (d : String) : Name := (externDecl[d]?).getD (declOf d)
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
    -- The first definition of the rule, for its docstring and location.
    if let some sr := rules.find? (·.name.str == n) then
      if let some d := src.docOf sr then addDocStringCore decl d
      if let some stx := src.syntaxAt sr.name.pos then
        addDeclarationRangesFromSyntax decl stx stx
    -- An integer rule may be a name for another, here or in another block.
    let (kind, arity, int?) := match rule with
      | .type a _ => (Resolve.Kind.type, a, if a == 0 then r.intValue? n else none)
      | .group a _ => (.group, a, none)
    modifyEnv (cddlRuleExt.addEntry · {
      decl, cddlName := n, kind, arity, int?, deps := deps.map depDecl })
    decls := decls.push decl
  -- Hover and go-to-definition on the names rules refer to.
  for sr in rules do
    for n in sr.refs do
      let decl? := if locals.contains n.str then
          (if usable.contains n.str then some (declOf n.str) else none)
        else externDecl[n.str]?
      if let (some decl, some stx) := (decl?, src.syntaxAt n.pos) then
        addConstInfo stx decl
  -- The schema, if the first rule can be its root.
  match r.firstRule? with
  | some first =>
    if decls[0]? == some (declOf first) then
      schemaDef doc blockName (← collect decls)
    else unless src.strict do
      logWarningAt blockName m!"no schema {blockName.getId} is defined, since its first rule {first} can't be used; use cddl_schema to make one from another rule"
  | none => logWarningAt blockName "there are no rules"

end Cwtch.Syntax
