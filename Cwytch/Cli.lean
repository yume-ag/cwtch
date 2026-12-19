import Cwytch.Parse
import Cwytch.Format
import Cwytch.Resolve
import Cwytch.Validator
import Cwytch.CBOR.Decode
import Cwytch.Explain

/-!
# The `cwytch` command

```
cwytch check    SCHEMA...
cwytch format   SCHEMA...
cwytch rules    SCHEMA...
cwytch validate [--rule NAME] [--hex] [--annotate] --cbor DATA SCHEMA...
```

A schema can be split over several files, which are read as one, in order.
This module doesn't import `Lean`, so the executable stays small.
-/

namespace Cwytch.Cli

def version : String := "0.1.0"

def usage : String := "cwytch: tools for CDDL (RFC 8610)

Usage:
  cwytch check    SCHEMA...   Read a schema and report every problem in it.
  cwytch format   SCHEMA...   Print a schema in a standard layout.
  cwytch rules    SCHEMA...   List the rules of a schema, and whether each can
                              be used for validation.
  cwytch validate [--rule NAME] [--hex] [--annotate] --cbor DATA SCHEMA...
                              Check CBOR data against a rule (by default the
                              first rule of the schema). If it doesn't match,
                              show where and why, on the parts of the data
                              that failed.
  cwytch help | --help        Show this message.
  cwytch --version            Show the version.

A schema may be split over several files; they are read as one, in order.

Options:
  -r, --rule NAME   The rule to check data against.
  -c, --cbor FILE   The CBOR data to check, or - for standard input.
      --hex         The data is written in hex (whitespace is ignored).
  -a, --annotate    Show the whole data, each part with the rule and type it
                    matched (✓), failed (✗) or wasn't checked against (·).

Exit status: 0 for success, 1 if a schema has errors or data is not valid,
2 if the input couldn't be read.

Not everything in RFC 8610 is supported yet; `check` and `rules` say what
isn't. `format` keeps comments before and after rules and group entries, and
moves comments from elsewhere to the nearest of those places."

structure Opts where
  rule : Option String := none
  cbor : Option String := none
  hex : Bool := false
  annotate : Bool := false
  files : Array String := #[]

def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "-r" :: n :: rest, o | "--rule" :: n :: rest, o => parseOpts rest { o with rule := some n }
  | "-c" :: f :: rest, o | "--cbor" :: f :: rest, o => parseOpts rest { o with cbor := some f }
  | "--hex" :: rest, o => parseOpts rest { o with hex := true }
  | "-a" :: rest, o | "--annotate" :: rest, o => parseOpts rest { o with annotate := true }
  | "--" :: rest, o => .ok { o with files := o.files ++ rest.toArray }
  | a :: rest, o =>
    if a.startsWith "-" && a != "-" then
      if ["-r", "--rule", "-c", "--cbor"].contains a then .error s!"{a} needs a value"
      else .error s!"unknown option {a}"
    else parseOpts rest { o with files := o.files.push a }

/-- A failure to report, with the exit status to give. -/
structure Failure where
  msg : String
  code : UInt32 := 2

abbrev CliM := ExceptT Failure IO

def failWith {α : Type} (msg : String) (code : UInt32 := 2) : CliM α := throw { msg, code }

def readText (path : String) : CliM String := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok s => pure s
  | .error e => failWith s!"cwytch: can't read {path}: {e}"

partial def readAll (s : IO.FS.Stream) (acc : ByteArray := .empty) : IO ByteArray := do
  let chunk ← s.read 65536
  if chunk.isEmpty then return acc else readAll s (acc ++ chunk)

def readBytes (path : String) : CliM ByteArray := do
  let read : IO ByteArray := do
    if path == "-" then readAll (← IO.getStdin) else IO.FS.readBinFile path
  match ← read.toBaseIO with
  | .ok s => pure s
  | .error e => failWith s!"cwytch: can't read {path}: {e}"

/-- Parse every file of a schema. -/
def parseAll (files : Array String) : CliM (Array Surface.File) := do
  if files.isEmpty then failWith "cwytch: no schema given (see cwytch --help)"
  files.mapM fun path => do
    match Parse.parseFile (← readText path) path with
    | .ok f => pure f
    | .error e => failWith s!"{e.pos}: error: {e.msg}"

def resolveAll (files : Array String) : CliM Resolve.Resolved := do
  let parsed ← parseAll files
  return Resolve.resolve (parsed.toList.flatMap (·.rules))

def check (o : Opts) : CliM Unit := do
  let r ← resolveAll o.files
  let problems := r.problems
  for d in problems do IO.println d
  let errors := (problems.filter (!·.unsupported)).size
  let unsupported := problems.size - errors
  IO.println s!"{r.order.size} rules: {errors} error(s), {unsupported} not supported yet"
  if errors > 0 then throw { msg := "", code := 1 }

def format (o : Opts) : CliM Unit := do
  let parsed ← parseAll o.files
  IO.print ("\n".intercalate (parsed.toList.map Format.file))

def rules (o : Opts) : CliM Unit := do
  let r ← resolveAll o.files
  let usable := r.usable
  let rows := r.order.toList.map fun n =>
    let i := r.infos[n]?.getD default
    let name := n ++ (if i.params.isEmpty then "" else "<" ++ ", ".intercalate i.params ++ ">")
    let kind := toString (r.kinds[n]?.getD .type)
    let status := match r.rule? n with
      | some (.ok (_, deps)) =>
        if usable.contains n then "ok"
        else
          let bad := deps.filter (!usable.contains ·)
          s!"uses {", ".intercalate bad.toList}, which can't be used"
      | some (.error d) => s!"{if d.unsupported then "not supported yet" else "error"}: {d.msg}"
      | none => ""
    (name, kind, status)
  let w := rows.foldl (fun m (n, _, _) => max m n.length) 0
  for (n, k, s) in rows do
    IO.println s!"{n.pushn ' ' (w - n.length)}  {k.pushn ' ' (5 - k.length)}  {s}"

def validate (o : Opts) : CliM Unit := do
  let some dataPath := o.cbor | failWith "cwytch: validate needs --cbor DATA"
  let r ← resolveAll o.files
  let some root := o.rule <|> r.firstRule? | failWith "cwytch: the schema has no rules"
  let schema ← match r.schema root with
    | .ok s => pure s
    | .error ds =>
      failWith (s!"cwytch: rule {root} can't be used for validation:\n" ++
        "\n".intercalate (ds.toList.map toString)) 1
  let raw ← readBytes dataPath
  let bytes ← if o.hex then
      match (String.fromUTF8? raw).bind Resolve.decodeHex with
      | some b => pure (ByteArray.mk b.toArray)
      | none => failWith s!"cwytch: {dataPath} is not hex"
    else pure raw
  let v ← match CBOR.decode bytes with
    | .ok v => pure v
    | .error e => failWith s!"cwytch: {dataPath} is not CBOR the validator can read: {e}"
  match explain schema v with
  | none =>
    IO.println s!"valid: {dataPath} matches {root}"
    if o.annotate then IO.println (annotate schema v).render
  | some a =>
    let first := match a.firstFailure with
      | some (path, msg) => s!"\n  at {path}: {msg}"
      | none => ""
    let tree := if o.annotate then a.render else a.prune.render
    failWith s!"invalid: {dataPath} does not match {root}{first}\n\n{tree}" 1

def run (args : List String) : CliM Unit := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => IO.println usage
  | ["--version"] | ["version"] => IO.println s!"cwytch {version}"
  | cmd :: rest =>
    let o ← match parseOpts rest {} with
      | .ok o => pure o
      | .error e => failWith s!"cwytch: {e} (see cwytch --help)"
    match cmd with
    | "check" => check o
    | "format" => format o
    | "rules" => rules o
    | "validate" => validate o
    | _ => failWith s!"cwytch: unknown command {cmd} (see cwytch --help)"

def main (args : List String) : IO UInt32 := do
  match ← (run args).run with
  | .ok () => return 0
  | .error f =>
    unless f.msg.isEmpty do IO.eprintln f.msg
    return f.code

end Cwytch.Cli
