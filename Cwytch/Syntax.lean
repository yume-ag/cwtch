import Lean
import Cwytch.Ast
import Cwytch.Syntax.Env

/-!
# CDDL notation inside Lean

```
cddl example_schema where
  header = [header_body, body_signature : signature]
  signature = bytes .size 64
  protocol_version = (major, uint)
```

makes a Lean constant per rule (`example_schema.header`, ...) and a schema
`example_schema : Cwytch.Schema`. Every name is resolved while the file
compiles: a misspelled reference is an error at that name, and so is using a
group where a type is expected, or giving a generic rule the wrong number of
arguments.

## Modularity

Rules are Lean constants, so they are shared with Lean's own tools: a later
`cddl` block can refer to `Crypto.hash32`, or to `hash32` after `open Crypto`,
from the same file or any file that imports it. A schema collects the rules
it needs by following references, much as Huddle's `collectFrom` does.
References in the AST use the rule's CDDL name, so two different rules with
the same CDDL name can't end up in one schema; that is reported as an error.

## Generics

`set<a> = #6.258([* a]) / [* a]` defines a generic rule; `set<uint>`
instantiates it. Generic rules stay generic in the AST (see `Cwytch.Ast`), so
they can be imported and instantiated elsewhere.

Differences from RFC 8610, for now:

* names are Lean identifiers, so no `-`, `$` or `@` (`$hash32` becomes
  `hash32`, `kes-period` becomes `kes_period`);
* entries in a group need commas;
* `name = ( ... )` always defines a group, and parentheses are not available
  for grouping types;
* the only control operator is `.size`, and there are no sockets;
* generic arguments are types, and a generic rule's parameters can't be used
  as range bounds.
-/

namespace Cwytch.Syntax

open Lean Elab Command

declare_syntax_cat cddl_type
declare_syntax_cat cddl_bound
declare_syntax_cat cddl_occ
declare_syntax_cat cddl_entry
declare_syntax_cat cddl_rule

syntax num : cddl_bound
syntax "-" noWs num : cddl_bound
syntax ident : cddl_bound

syntax "?" : cddl_occ
syntax "*" (noWs num)? : cddl_occ
syntax "+" : cddl_occ
syntax atomic(num noWs "*") (noWs num)? : cddl_occ

syntax cddlSeq := sepBy(cddl_entry, ",", ", ", allowTrailingSep)
syntax cddlGroup := sepBy1(cddlSeq, "//", " // ")

syntax:max ident : cddl_type
/-- An instance of a generic rule, `set<uint>`. -/
syntax:max ident noWs "<" cddl_type,+ ">" : cddl_type
syntax:max num : cddl_type
syntax:max "-" noWs num : cddl_type
syntax:max str : cddl_type
syntax:max cddl_bound ".." cddl_bound : cddl_type
syntax:max "[" cddlGroup "]" : cddl_type
syntax:max "{" cddlGroup "}" : cddl_type
syntax:max "#6." noWs num "(" cddl_type ")" : cddl_type
/-- A control operator, such as `bytes .size 32` or `tstr .size (1..64)`. -/
syntax:50 cddl_type:51 "." noWs ident (num <|> ("(" num ".." num ")")) : cddl_type
syntax:10 cddl_type:10 " / " cddl_type:11 : cddl_type

/-- A bareword key: a text key in a map, a comment in an array. -/
syntax (cddl_occ)? ident " : " cddl_type : cddl_entry
/-- A literal key, `0 : uint`. -/
syntax (cddl_occ)? num " : " cddl_type : cddl_entry
syntax (cddl_occ)? str " : " cddl_type : cddl_entry
syntax (cddl_occ)? cddl_type " => " cddl_type : cddl_entry
syntax (cddl_occ)? cddl_type : cddl_entry
syntax "(" cddlGroup ")" : cddl_entry

-- `(noWs "<" ident,+ ">")?` holds generic parameters, as in `set<a> = [* a]`.
syntax ident (noWs "<" ident,+ ">")? " = " "(" cddlGroup ")" : cddl_rule
syntax ident (noWs "<" ident,+ ">")? " = " cddl_type : cddl_rule

/-- Define CDDL rules. `cddl N where r = ...` makes a constant `N.r` for each
rule, and `N : Cwytch.Schema` holding these rules and everything they refer
to, rooted at the first. -/
syntax (name := cddlCmd) (docComment)? "cddl " ident " where" (ppLine cddl_rule)+ : command

/-- `cddl_schema S := N.r` collects rule `N.r` and everything it refers to
into a schema rooted at `r`. -/
syntax (name := cddlSchemaCmd) (docComment)? "cddl_schema " ident " := " ident : command

/-! ## Elaboration -/

/-- What a name in a rule body refers to. -/
inductive Target where
  | param (i : Nat)
  | rule (info : RuleInfo)
  | prelude (t : Term)

structure Ctx where
  /-- Rules of the block being elaborated, by CDDL name. -/
  locals : List (String × RuleInfo)
  /-- Parameters of the rule being elaborated. -/
  params : List String := []
  /-- Constants of the rules referred to so far. -/
  deps : IO.Ref (Array Name)

def preludeTy (n : String) : Option (MacroM Term) :=
  match n with
  | "any" => some `(Cwytch.Ty.any)
  | "uint" => some `(Cwytch.Ty.uint)
  | "nint" => some `(Cwytch.Ty.nint)
  | "int" => some `(Cwytch.Ty.alt .uint .nint)
  | "tstr" | "text" => some `(Cwytch.Ty.tstr)
  | "bstr" | "bytes" => some `(Cwytch.Ty.bstr)
  | "bool" => some `(Cwytch.Ty.bool)
  | "true" => some `(Cwytch.Ty.boolLit true)
  | "false" => some `(Cwytch.Ty.boolLit false)
  | "null" | "nil" => some `(Cwytch.Ty.null)
  | "undefined" => some `(Cwytch.Ty.undefined)
  | _ => none

/-- Find a rule defined by an earlier `cddl` block, through Lean's name
resolution (so namespaces and `open` apply). -/
def resolveImported (x : Ident) : CommandElabM (Option RuleInfo) := do
  let env ← getEnv
  let cands ← try liftCoreM (realizeGlobalConstWithInfos x) catch _ => pure []
  return cands.findSome? (getRuleInfo? env)

def resolve (ctx : Ctx) (x : Ident) : CommandElabM Target := do
  let n := x.getId.toString
  if let some i := ctx.params.idxOf? n then return .param i
  if let some info := ctx.locals.lookup n then return .rule info
  if let some info ← resolveImported x then return .rule info
  if let some t := preludeTy n then return .prelude (← liftMacroM t)
  throwErrorAt x "unknown rule {n}"

/-- Resolve a reference to a rule, checking the number of arguments. -/
def resolveRule (ctx : Ctx) (x : Ident) (nargs : Nat) : CommandElabM Target := do
  let t ← resolve ctx x
  match t with
  | .rule info =>
    unless info.arity == nargs do
      if info.arity == 0 then
        throwErrorAt x "{x.getId} is not generic, but is given {nargs} argument(s)"
      else
        throwErrorAt x "{x.getId} takes {info.arity} argument(s), but is given {nargs}"
    ctx.deps.modify (·.push info.decl)
  | .param _ | .prelude _ =>
    unless nargs == 0 do throwErrorAt x "{x.getId} is not generic"
  return t

def bound (ctx : Ctx) : TSyntax `cddl_bound → CommandElabM Int
  | `(cddl_bound| $n:num) => pure n.getNat
  | `(cddl_bound| -$n:num) => pure (-(n.getNat : Int))
  | `(cddl_bound| $x:ident) => do
    match ← resolve ctx x with
    | .rule { int? := some i, .. } => pure i
    | _ => throwErrorAt x "{x.getId} is not a rule defined as an integer, so it can't bound a range"
  | stx => throwErrorAt stx "unsupported range bound"

def occ : Option (TSyntax `cddl_occ) → CommandElabM Term
  | none => `(Cwytch.Occ.one)
  | some o => match o with
    | `(cddl_occ| ?) => `(Cwytch.Occ.opt)
    | `(cddl_occ| *$[$m:num]?) => match m with
      | some m => `(Cwytch.Occ.mk 0 (some $m))
      | none => `(Cwytch.Occ.many)
    | `(cddl_occ| +) => `(Cwytch.Occ.some1)
    | `(cddl_occ| $n:num*$[$m:num]?) => match m with
      | some m => `(Cwytch.Occ.mk $n (some $m))
      | none => `(Cwytch.Occ.mk $n none)
    | stx => throwErrorAt stx "unsupported occurrence indicator"

def checkControl (op : Ident) : CommandElabM Unit :=
  unless op.getId == `size do throwErrorAt op "unsupported control operator .{op.getId}"

def quoteInt (i : Int) : CommandElabM Term :=
  if 0 ≤ i then `(($(quote i.toNat) : Int)) else `((-$(quote (-i).toNat) : Int))

mutual
/-- A reference used as a type, with its arguments. -/
partial def tyRef (ctx : Ctx) (x : Ident) (args : Array (TSyntax `cddl_type)) :
    CommandElabM Term := do
  match ← resolveRule ctx x args.size with
  | .param i => `(Cwytch.Ty.param $(quote i))
  | .prelude t => pure t
  | .rule info =>
    if info.kind == .group then
      throwErrorAt x "{x.getId} is a group, but a type is expected here; wrap it as [{x.getId}] or \{{x.getId}}"
    let args ← args.mapM (ty ctx)
    `(Cwytch.Ty.ref $(quote info.cddlName) [$args,*])

partial def ty (ctx : Ctx) (stx : TSyntax `cddl_type) : CommandElabM Term :=
  match stx with
  | `(cddl_type| $x:ident) => tyRef ctx x #[]
  | `(cddl_type| $x:ident< $args:cddl_type,* >) => tyRef ctx x args.getElems
  | `(cddl_type| $n:num) => `(Cwytch.Ty.intLit $n)
  | `(cddl_type| -$n:num) => `(Cwytch.Ty.intLit (-$n))
  | `(cddl_type| $s:str) => `(Cwytch.Ty.textLit $s)
  | `(cddl_type| $lo:cddl_bound .. $hi:cddl_bound) => do
    `(Cwytch.Ty.range $(← quoteInt (← bound ctx lo)) $(← quoteInt (← bound ctx hi)))
  | `(cddl_type| [ $g:cddlGroup ]) => do `(Cwytch.Ty.array $(← group ctx g))
  | `(cddl_type| { $g:cddlGroup }) => do `(Cwytch.Ty.map $(← group ctx g))
  | `(cddl_type| #6.$n:num ( $t:cddl_type )) => do `(Cwytch.Ty.tag $n $(← ty ctx t))
  | `(cddl_type| $t:cddl_type .$op:ident $n:num) => do
    checkControl op
    `(Cwytch.Ty.size $(← ty ctx t) $n $n)
  | `(cddl_type| $t:cddl_type .$op:ident ( $lo:num .. $hi:num )) => do
    checkControl op
    `(Cwytch.Ty.size $(← ty ctx t) $lo $hi)
  | `(cddl_type| $a:cddl_type / $b:cddl_type) => do
    `(Cwytch.Ty.alt $(← ty ctx a) $(← ty ctx b))
  | _ => throwErrorAt stx "unsupported CDDL type"

/-- If `t` names a group rule, the reference to splice it in. -/
partial def groupRef? (ctx : Ctx) (t : TSyntax `cddl_type) : CommandElabM (Option Term) := do
  let (x, args) ← match t with
    | `(cddl_type| $x:ident) => pure (x, #[])
    | `(cddl_type| $x:ident< $args:cddl_type,* >) => pure (x, args.getElems)
    | _ => return none
  let n := x.getId.toString
  let isGroup ← match ctx.locals.lookup n with
    | some info => pure (info.kind == .group)
    | none =>
      if ctx.params.contains n then pure false
      else pure <| match ← resolveImported x with
        | some info => info.kind == .group
        | none => false
  unless isGroup do return none
  let .rule info ← resolveRule ctx x args.size | return none
  let args ← args.mapM (ty ctx)
  some <$> `(Cwytch.Group.ref $(quote info.cddlName) [$args,*])

partial def entry (ctx : Ctx) (stx : TSyntax `cddl_entry) : CommandElabM Term :=
  match stx with
  | `(cddl_entry| $[$o:cddl_occ]? $x:ident : $t:cddl_type) => do
    `(Cwytch.Group.entry $(← occ o) (some $(quote x.getId.toString)) $(← ty ctx t))
  | `(cddl_entry| $[$o:cddl_occ]? $n:num : $t:cddl_type) => do
    `(Cwytch.Group.kv $(← occ o) (Cwytch.Ty.intLit $n) $(← ty ctx t))
  | `(cddl_entry| $[$o:cddl_occ]? $s:str : $t:cddl_type) => do
    `(Cwytch.Group.kv $(← occ o) (Cwytch.Ty.textLit $s) $(← ty ctx t))
  | `(cddl_entry| $[$o:cddl_occ]? $k:cddl_type => $v:cddl_type) => do
    `(Cwytch.Group.kv $(← occ o) $(← ty ctx k) $(← ty ctx v))
  | `(cddl_entry| $[$o:cddl_occ]? $t:cddl_type) => do
    -- A bare name of a group rule splices that group in.
    if let some g ← groupRef? ctx t then
      if let some o := o then
        throwErrorAt o "occurrence indicators on groups are not supported yet"
      return g
    `(Cwytch.Group.entry $(← occ o) none $(← ty ctx t))
  | `(cddl_entry| ( $g:cddlGroup )) => group ctx g
  | _ => throwErrorAt stx "unsupported group entry"

partial def group (ctx : Ctx) (stx : TSyntax `Cwytch.Syntax.cddlGroup) : CommandElabM Term := do
  let `(cddlGroup| $seqs:cddlSeq//*) := stx | throwErrorAt stx "unsupported group"
  let seqs ← seqs.getElems.mapM fun s => do
    let `(cddlSeq| $es:cddl_entry,*) := s | throwErrorAt s "unsupported group"
    let es ← es.getElems.mapM (entry ctx)
    match es.back? with
    | none => `(Cwytch.Group.empty)
    | some last => es.pop.foldrM (fun e acc => `(Cwytch.Group.seq $e $acc)) last
  match seqs.back? with
  | none => `(Cwytch.Group.empty)
  | some last => seqs.pop.foldrM (fun g acc => `(Cwytch.Group.alt $g $acc)) last
end

/-- The parts of a rule declaration. -/
structure RuleSyntax where
  name : Ident
  params : Array Ident
  body : Sum (TSyntax `Cwytch.Syntax.cddlGroup) (TSyntax `cddl_type)

def ruleSyntax (r : TSyntax `cddl_rule) : CommandElabM RuleSyntax := do
  -- Children: name, optional `< params >`, "=", then the body.
  let name : Ident := ⟨r.raw[0]⟩
  let params : Array Ident :=
    if r.raw[1].getNumArgs == 3 then r.raw[1][1].getSepArgs.map (⟨·⟩) else #[]
  -- A group rule is `name params = ( group )`, a type rule `name params = type`.
  if r.raw.getNumArgs == 6 then return { name, params, body := .inl ⟨r.raw[4]⟩ }
  else if r.raw.getNumArgs == 4 then return { name, params, body := .inr ⟨r.raw[3]⟩ }
  else throwErrorAt r "unsupported rule"

/-- Every rule reachable from `roots`, each once, in the order found. -/
def collect (roots : Array Name) : CommandElabM (Array RuleInfo) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out : Array RuleInfo := #[]
  let mut todo := roots.toList
  let mut byName : Std.HashMap String Name := {}
  while true do
    match todo with
    | [] => break
    | d :: rest =>
      todo := rest
      if seen.contains d then continue
      seen := seen.insert d
      let some info := getRuleInfo? env d | throwError "{d} is not a CDDL rule"
      if let some other := byName[info.cddlName]? then
        throwError "two different rules are both called {info.cddlName} in CDDL: {other} and {d}"
      byName := byName.insert info.cddlName d
      out := out.push info
      todo := todo ++ info.deps.toList
  return out

def schemaDef (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) (name : Ident)
    (rules : Array RuleInfo) : CommandElabM Unit := do
  let some root := rules[0]? | throwError "empty schema"
  let entries ← rules.mapM fun i => `(($(mkIdent i.decl) : Cwytch.NamedRule).toPair)
  elabCommand (← `($[$doc:docComment]? def $name : Cwytch.Schema :=
    { rules := [$entries,*], root := $(quote root.cddlName) }))

@[command_elab cddlCmd] def elabCddl : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let blockName : Ident := ⟨stx[2]⟩
  let rules ← (stx[4].getArgs.map (⟨·⟩) : Array (TSyntax `cddl_rule)).mapM ruleSyntax
  let ns := (← getCurrNamespace) ++ blockName.getId
  -- First pass: names, kinds and arities, so references can go forwards.
  let mut locals : List (String × RuleInfo) := []
  for r in rules do
    let n := r.name.getId.toString
    if (locals.lookup n).isSome then throwErrorAt r.name "rule {n} is defined twice"
    let int? : Option Int := match r.body with
      | .inr t => match t with
        | `(cddl_type| $i:num) => some i.getNat
        | `(cddl_type| -$i:num) => some (-(i.getNat : Int))
        | _ => none
      | .inl _ => none
    let info : RuleInfo := {
      decl := ns ++ r.name.getId, cddlName := n, arity := r.params.size, int?,
      kind := if r.body matches .inl _ then .group else .type }
    locals := locals ++ [(n, info)]
  -- Second pass: elaborate each body to a constant, and record it.
  for r in rules do
    let some info := locals.lookup r.name.getId.toString | unreachable!
    let deps ← IO.mkRef #[]
    let ctx : Ctx := { locals, params := r.params.toList.map (·.getId.toString), deps }
    let body ← match r.body with
      | .inl g => do `(Cwytch.Rule.group $(quote info.arity) $(← group ctx g))
      | .inr t => do `(Cwytch.Rule.type $(quote info.arity) $(← ty ctx t))
    let declId := mkIdentFrom r.name info.decl
    elabCommand (← `(def $declId : Cwytch.NamedRule :=
      { name := $(quote info.cddlName), rule := $body }))
    modifyEnv (cddlRuleExt.addEntry · { info with deps := ← deps.get })
  schemaDef doc blockName (← collect (locals.toArray.map (·.2.decl)))

@[command_elab cddlSchemaCmd] def elabCddlSchema : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let name : Ident := ⟨stx[2]⟩
  let root : Ident := ⟨stx[4]⟩
  let some info ← resolveImported root | throwErrorAt root "{root.getId} is not a CDDL rule"
  unless info.arity == 0 do throwErrorAt root "the root of a schema can't be generic"
  schemaDef doc name (← collect #[info.decl])

end Cwytch.Syntax
