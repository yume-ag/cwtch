import Lean
import Cwytch.Ast
import Cwytch.Parse
import Cwytch.Syntax.Env
import Cwytch.Syntax.Elab

/-!
# CDDL notation inside Lean

```
cddl example_schema where
  header = [header_body, body_signature: signature]
  signature = bytes .size 64
  protocol_version = (major, uint)   ; a group
```

makes a Lean constant per rule (`example_schema.header`, ...) and a schema
`example_schema : Cwytch.Schema`, rooted at the first rule.

The body of a block is CDDL as in a `.cddl` file (RFC 8610): it is read by
`Cwytch.Parse`, not by Lean's parser, so names may hold `-`, `$` and `@`,
commas between entries are optional, sockets (`/=`, `//=`) work, and
comments start with `;`. The body is every line after `where` up to the
first line that starts in column 0, so rules must be indented, and Lean
comments (`--`) can't be used inside a block.

Every name is resolved while the file compiles: a misspelled reference is an
error at that name, and so is using a group where a type is expected, giving
a generic rule the wrong number of arguments, or using what the core can't
express yet.

## Modularity

Rules are Lean constants, so they are shared with Lean's own tools: a later
`cddl` block can refer to `Crypto.hash32`, or to `hash32` after `open Crypto`,
from the same file or any file that imports it. A schema collects the rules
it needs by following references, much as Huddle's `collectFrom` does.
References in the AST use the rule's CDDL name, so two different rules with
the same CDDL name can't end up in one schema; that is reported as an error.
-/

namespace Cwytch.Syntax

open Lean Elab Command Parser

/-- The body of a `cddl` block: from here to the end of the last line before
the first line that starts in column 0 with anything but `;` (a CDDL
comment). -/
partial def cddlBodyFn : ParserFn := fun c s =>
  let start := s.pos
  -- `stop` is just after the last character of the body that isn't
  -- whitespace.
  let rec go (p stop : String.Pos.Raw) (lineStart : Bool) : String.Pos.Raw :=
    if c.atEnd p then stop
    else
      let ch := c.get p
      if lineStart && !(ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' || ch == ';') then stop
      else
        let next := c.next p
        go next (if ch.isWhitespace then stop else next) (ch == '\n')
  -- The whitespace after `where` may have taken us to the start of a line.
  let atLineStart := start != 0 && c.get (c.prev start) == '\n'
  let stop := go start start atLineStart
  if stop == start then s.mkErrorAt "CDDL rules, indented, after 'where'" start
  else s.setPos stop

def cddlBody : Parser := { fn := rawFn cddlBodyFn (trailingWs := true) }

@[combinator_formatter cddlBody] def cddlBody.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer cddlBody] def cddlBody.parenthesizer : PrettyPrinter.Parenthesizer := pure ()

/-- Define CDDL rules. `cddl N where r = ...` makes a constant `N.r` for each
rule, and `N : Cwytch.Schema` holding these rules and everything they refer
to, rooted at the first. The rules are CDDL, as in a `.cddl` file, indented. -/
@[command_parser] def cddlCmd := leading_parser
  optional Command.docComment >> "cddl " >> ident >> " where" >> cddlBody

/-- `cddl_schema S := N.r` collects rule `N.r` and everything it refers to
into a schema rooted at `r`. -/
syntax (name := cddlSchemaCmd) (docComment)? "cddl_schema " ident " := " ident : command

/-- Is `c` part of a name or literal, for the extent of a token in messages? -/
def isTokenChar (c : Char) : Bool := c.isAlphanum || "-_.$@'\"".contains c

@[command_elab cddlCmd] def elabCddl : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let blockName : Ident := ⟨stx[2]⟩
  let body := stx[4]
  let some start := body.getPos? | throwErrorAt body "a cddl block needs a body"
  let fileMap ← getFileMap
  let startPos := fileMap.toPosition start
  -- Pad the text so that its lines and columns are the Lean file's.
  let text := "".pushn '\n' (startPos.line - 1) ++ "".pushn ' ' startPos.column ++ body.getAtomVal
  -- The token at a position in `text`, as syntax in the Lean file.
  let syntaxAt (p : Surface.Pos) : Option Syntax := Id.run do
    let pos := fileMap.ofPosition ⟨p.line, p.col - 1⟩
    let src := fileMap.source
    let mut stop := pos
    while !stop.atEnd src && isTokenChar (stop.get src) do stop := stop.next src
    if stop == pos && !pos.atEnd src then stop := pos.next src
    return some (Syntax.ofRange ⟨pos, stop⟩)
  match Parse.parseFile text with
  | .error e => throwErrorAt ((syntaxAt e.pos).getD body) e.msg
  | .ok f =>
    defineRules doc blockName f.rules {
      syntaxAt, ref := body, strict := true, showPos := false
      -- Comments just before a rule become its docstring.
      docOf := fun r =>
        if r.before.isEmpty then none else some ("\n".intercalate (r.before.map (·.trimAscii.toString))) }

@[command_elab cddlSchemaCmd] def elabCddlSchema : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let name : Ident := ⟨stx[2]⟩
  let root : Ident := ⟨stx[4]⟩
  let some info ← resolveImported root | throwErrorAt root "{root.getId} is not a CDDL rule"
  unless info.arity == 0 do throwErrorAt root "the root of a schema can't be generic"
  schemaDef doc name (← collect #[info.decl])

end Cwytch.Syntax
