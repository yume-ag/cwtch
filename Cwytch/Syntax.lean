import Lean
import Cwytch.Ast

/-!
# CDDL notation inside Lean

```
cddl example_schema where
  header = [header_body, body_signature : signature]
  signature = bytes .size 64
  protocol_version = (major, uint)
```

elaborates to `def example_schema : Cwytch.Schema`. Every name is resolved
while the file compiles: a misspelled reference is an error at that name, and
using a group where a type is expected (or the reverse) is too.

Differences from RFC 8610, for now:

* names are Lean identifiers, so no `-`, `$` or `@` (`$hash32` becomes
  `hash32`, `kes-period` becomes `kes_period`);
* entries in a group need commas;
* `name = ( ... )` always defines a group, and parentheses are not available
  for grouping types;
* the only control operator is `.size`, and there are no generics or sockets.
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

syntax ident " = " "(" cddlGroup ")" : cddl_rule
syntax ident " = " cddl_type : cddl_rule

/-- Define a `Cwytch.Schema` in CDDL notation. The first rule is the root. -/
syntax (name := cddlCmd) (docComment)? "cddl " ident " where" (ppLine cddl_rule)+ : command

/-! ## Elaboration -/

/-- What is known about the rules being defined. -/
structure Ctx where
  types : List String
  groups : List String
  /-- Rules whose body is an integer literal, usable as range bounds. -/
  ints : List (String × Int)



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

def bound (ctx : Ctx) : TSyntax `cddl_bound → CommandElabM Int
  | `(cddl_bound| $n:num) => pure n.getNat
  | `(cddl_bound| -$n:num) => pure (-(n.getNat : Int))
  | `(cddl_bound| $x:ident) =>
    match ctx.ints.lookup x.getId.toString with
    | some i => pure i
    | none => throwErrorAt x "{x.getId} is not a rule defined as an integer, so it can't bound a range"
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
partial def ty (ctx : Ctx) (stx : TSyntax `cddl_type) : CommandElabM Term :=
  match stx with
  | `(cddl_type| $x:ident) => do
    let n := x.getId.toString
    if ctx.types.contains n then `(Cwytch.Ty.ref $(quote n))
    else if ctx.groups.contains n then
      throwErrorAt x "{n} is a group, but a type is expected here; wrap it as [{n}] or \{{n}}"
    else match preludeTy n with
      | some t => liftMacroM t
      | none => throwErrorAt x "unknown rule {n}"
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
    `(Cwytch.Ty.size $(← ty ctx t) 0 $n)
  | `(cddl_type| $t:cddl_type .$op:ident ( $lo:num .. $hi:num )) => do
    checkControl op
    `(Cwytch.Ty.size $(← ty ctx t) $lo $hi)
  | `(cddl_type| $a:cddl_type / $b:cddl_type) => do
    `(Cwytch.Ty.alt $(← ty ctx a) $(← ty ctx b))
  | _ => throwErrorAt stx "unsupported CDDL type"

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
    if let `(cddl_type| $x:ident) := t then
      if ctx.groups.contains x.getId.toString then
        if let some o := o then
          throwErrorAt o "occurrence indicators on groups are not supported yet"
        return ← `(Cwytch.Group.ref $(quote x.getId.toString))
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

@[command_elab cddlCmd] def elabCddl : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let name : Ident := ⟨stx[2]⟩
  let rules : Array (TSyntax `cddl_rule) := stx[4].getArgs.map (⟨·⟩)
  -- First pass: names and kinds of all rules, so references can go forwards.
  let mut ctx : Ctx := { types := [], groups := [], ints := [] }
  let mut seen : Array String := #[]
  for r in rules do
    let (x, isGroup) ← match r with
      | `(cddl_rule| $x:ident = ( $_:cddlGroup )) => pure (x, true)
      | `(cddl_rule| $x:ident = $_:cddl_type) => pure (x, false)
      | _ => throwErrorAt r "unsupported rule"
    let n := x.getId.toString
    if seen.contains n then throwErrorAt x "rule {n} is defined twice"
    seen := seen.push n
    if isGroup then
      ctx := { ctx with groups := n :: ctx.groups }
    else
      ctx := { ctx with types := n :: ctx.types }
      match r with
      | `(cddl_rule| $_:ident = $i:num) => ctx := { ctx with ints := (n, i.getNat) :: ctx.ints }
      | `(cddl_rule| $_:ident = -$i:num) =>
        ctx := { ctx with ints := (n, -(i.getNat : Int)) :: ctx.ints }
      | _ => pure ()
  -- Second pass: elaborate the bodies.
  let mut entries : Array Term := #[]
  for r in rules do
    match r with
    | `(cddl_rule| $x:ident = ( $g:cddlGroup )) =>
      entries := entries.push (← `(($(quote x.getId.toString), Cwytch.Rule.group $(← group ctx g))))
    | `(cddl_rule| $x:ident = $t:cddl_type) =>
      entries := entries.push (← `(($(quote x.getId.toString), Cwytch.Rule.type $(← ty ctx t))))
    | _ => throwErrorAt r "unsupported rule"
  let root := seen[0]!
  elabCommand (← `($[$doc:docComment]? def $name : Cwytch.Schema :=
    { rules := [$entries,*], root := $(quote root) }))

end Cwytch.Syntax
