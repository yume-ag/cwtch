import Cwtch.Parse
import Cwtch.Format
import Cwtch.Resolve
import Cwtch.Load
import Cwtch.Validator
import Cwtch.CBOR.Decode
import Cwtch.Explain
import Cwtch.Check
import Cwtch.Json
import Cwtch.Generate
import Cwtch.NearMiss
import Cwtch.Strict
import Cwtch.CBOR.Write
import Cwtch.Variants

/-!
# The `cwtch` command

```
cwtch check    SCHEMA...
cwtch format   SCHEMA...
cwtch rules    SCHEMA...
cwtch validate [--rule NAME] [--hex] [--annotate] [--format text|json]
                [--encoding PROFILE [--all-violations]] (--cbor DATA)...
                [--cbor-list FILE] [--max-input BYTES] SCHEMA...
cwtch generate [--rule NAME] [--count N] [--seed N] [--depth N] [--refused]
                [--invalid [--coverage]] [--variants] [--encoding PROFILE]
                [--format text|json] [--out DIR] SCHEMA...
```

A schema can be split over several files, which are read as one, in order.
This module doesn't import `Lean`, so the executable stays small.
-/

namespace Cwtch.Cli

def version : String := "0.1.0"

def usage : String := "cwtch: tools for CDDL (RFC 8610)

Usage:
  cwtch check    SCHEMA...   Read a schema and report every problem in it.
  cwtch format   SCHEMA...   Print a schema in a standard layout.
  cwtch rules    SCHEMA...   List the rules of a schema, and whether each can
                              be used for validation.
  cwtch validate [--rule NAME] [--hex] [--annotate] [--format text|json]
                  [--encoding PROFILE [--all-violations]] (--cbor DATA)...
                  [--cbor-list FILE] [--max-input BYTES] SCHEMA...
                              Check CBOR data against a rule (by default the
                              first rule of the schema). If it doesn't match,
                              show where and why, on the parts of the data
                              that failed. Each input is checked in turn
                              against the same schema.
  cwtch generate [--rule NAME] [--count N] [--seed N] [--depth N] [--refused]
                  [--invalid [--coverage]] [--encoding PROFILE]
                  [--variants [(--cbor DATA)... [--cbor-list FILE] [--hex]
                    [--max-input BYTES]]]
                  [--format text|json] [--out DIR] SCHEMA...
                              Generate data that matches a rule, at random
                              from a seed: the same seed gives the same data.
                              With --invalid, data that doesn't: valid data
                              with one thing changed. With --variants, valid
                              data written another way: generated, or the
                              data given with --cbor and --cbor-list.
  cwtch help | --help        Show this message, as --help after a command does.
  cwtch --version            Show the version.

A schema may be split over several files; they are read as one, in order.
Each command takes only the options shown for it.

Options:
  -r, --rule NAME   The rule to check data against.
  -c, --cbor FILE   CBOR data to check, or - for standard input. May be given
                    more than once. With generate --variants, data to make
                    variants of instead of generated values.
      --cbor-list FILE
                    A file naming CBOR data to check (or, with generate
                    --variants, to make variants of), one path per line, or
                    - for standard input.
      --hex         The data is written in hex (whitespace is ignored).
  -a, --annotate    Show the whole data, each part with the rule and type it
                    matched (✓), failed (✗) or wasn't checked against (·).
      --format F    text (the default), or json: one JSON object per input,
                    on its own line (JSON Lines), with the fields file, rule,
                    result (valid, invalid, encoding, unknown or error),
                    failure (path and reason) or error, and with --annotate
                    the tree.
      --encoding P  Also check how the data is written, against the profile
                    P: preferred (definite lengths, shortest arguments and
                    floats; RFC 8949 §4.1), deterministic (preferred, with
                    map keys sorted bytewise and distinct; §4.2.1),
                    canonical-7049 (RFC 7049 §3.9) or well-formed (any), or
                    rules separated by commas: definite-lengths,
                    shortest-arguments, shortest-floats, bytewise-keys,
                    length-first-keys, distinct-keys. The CBOR the schema
                    says a byte string holds (.cbor, .cborseq) is checked too,
                    for valid data. Data written otherwise has result
                    encoding, with the first part that breaks a rule (path,
                    byte offset, and the part with encoding indicators such
                    as [_ 1] and 0_0), and what the schema says of it: in json,
                    the fields profile, encoding (rule, path, embedded,
                    offset, detail, part) and schema (valid, invalid or
                    unknown), with failure if it doesn't match.
      --all-violations
                    With --encoding, every part that breaks a rule, not
                    only the first (in json, the field violations: rule,
                    path, embedded, offset and detail of each). Embedded
                    CBOR is checked even when the data itself breaks a rule.
      --fuel N      How far the validator may go before giving up (default
                    1048576, 2^20). Deeply nested data may need more; a run that
                    gives up has no verdict (result unknown, exit status 2),
                    and more fuel never changes a verdict.
      --max-input N An input larger than N bytes (default 16777216, 16 MiB)
                    isn't checked: it has no verdict (result error, exit
                    status 2). Checking takes about 100 bytes of memory
                    for each byte of input; running out of memory ends cwtch
                    with exit status 1, as if the data were invalid.

Options for generate:
      --count N     How many different values to generate (default 10).
      --seed N      The seed (default 0).
      --depth N     How deep values may nest, counting each step down the
                    schema (default 48).
      --steps N     How many steps building one value may take (default
                    20000). A value with many parts may need more.
      --refused     Also show the candidates the validator refused: data built
                    the generative way (an alternative, a number of
                    repetitions, then the parts) that the schema's ordered
                    choices and greedy repetitions don't match, with why.
      --format F    text (the default): diagnostic notation, one value a line;
                    or json: one JSON object a value (JSON Lines), with the
                    fields index, rule, result (valid or refused), hex, diag,
                    and for a refused one, failure (path and reason).
      --invalid     Generate near misses instead: valid data with one change
                    aimed at one part, such as a number just outside its
                    range, an item too many, or a required member removed.
                    Each is checked: one the validator still accepts is
                    dropped. Each is shown with the change and where the
                    validator says it fails; in json, with the fields
                    result (invalid), change (kind, path and target) and
                    failure (path and reason, and relation: at, inside,
                    above or elsewhere, from the change).
      --coverage    With --invalid, show on standard error, for each rule,
                    part and kind of change, how many changes were offered,
                    tried, kept and absorbed (still valid). A change of a
                    kind that is always absorbed (marked never kept) can
                    show a choice that decides nothing, as the upper end of
                    0..10 in 0..10 / uint.
      --variants    Generate encoding variants instead: valid data written
                    another way, with one change to how one item is written
                    (a longer argument, an indefinite length, a string in
                    chunks, a wider float, two map entries swapped). Each is
                    shown with the change, where, and the named profiles it
                    meets; in json, with the fields change (kind, path and
                    keeps: whether the data item is the same) and profiles.
                    A wider float or swapped entries can change a map's
                    picks, so those are checked, and dropped if not valid.
                    With --encoding P, encoding near misses: each value is
                    written in P and changed to break exactly one rule of
                    P, shown with the rule (in json, breaks: rule, path,
                    offset and detail).
      --encoding P  Write each value in the profile P (as for validate):
                    definite lengths and shortest arguments, floats narrowed
                    and map keys sorted if P asks. A value is kept only if,
                    as written, it keeps the rules of P and gets the same
                    verdict: sorting a map's entries can change which
                    members a map type picks, and a near miss that repeats
                    a key breaks P if P wants distinct keys.
      --out DIR     Also write each value to DIR/NNNNN.cbor (refused ones to
                    DIR/refused/NNNNN.cbor).
  -r and --fuel are as for validate. A summary goes to standard error. Exit
  status 1 if no value was generated.

Exit status: 0 for success, 1 if a schema has errors or data is not valid
(or not written as --encoding asks),
2 if an input couldn't be read or got no verdict (with several inputs, the
others are still checked), and 141 if the output is cut short (| head).

Not everything in RFC 8610 is supported yet; `check` and `rules` say what
isn't. `format` keeps comments before and after rules and group entries, and
moves comments from elsewhere to the nearest of those places."

inductive OutFormat where
  | text
  | json
  deriving BEq

/-- The largest input `validate` checks by default: 16 MiB. At about 100 bytes
of memory per input byte for many small items, and about 260 to explain a
failure, that is at most about 1.6 GB to check and 4 GB to explain. -/
def defaultMaxInput : Nat := 16 * 1024 * 1024

structure Opts where
  rule : Option String := none
  cbor : Array String := #[]
  cborList : Option String := none
  hex : Bool := false
  annotate : Bool := false
  format : OutFormat := .text
  fuel : Nat := defaultFuel
  maxInput : Nat := defaultMaxInput
  count : Nat := 10
  seed : Nat := 0
  depth : Nat := 48
  steps : Nat := 20000
  refused : Bool := false
  invalid : Bool := false
  variants : Bool := false
  coverage : Bool := false
  out : Option String := none
  encoding : Option CBOR.Profile := none
  allViolations : Bool := false
  help : Bool := false
  files : Array String := #[]
  /-- The options given, by their long names, in order. -/
  given : Array String := #[]

/-- `o`, having seen the option `flag`. -/
def Opts.saw (o : Opts) (flag : String) : Opts := { o with given := o.given.push flag }

/-- The value of a numeric option. -/
def number (flag n : String) : Except String Nat :=
  match n.toNat? with
  | some k => .ok k
  | none => .error s!"{flag} needs a number, not {n}"

def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "-r" :: n :: rest, o | "--rule" :: n :: rest, o => parseOpts rest { o.saw "--rule" with rule := some n }
  | "-c" :: f :: rest, o | "--cbor" :: f :: rest, o =>
    parseOpts rest { o.saw "--cbor" with cbor := o.cbor.push f }
  | "--cbor-list" :: f :: rest, o => parseOpts rest { o.saw "--cbor-list" with cborList := some f }
  | "--format" :: "text" :: rest, o => parseOpts rest { o.saw "--format" with format := .text }
  | "--format" :: "json" :: rest, o => parseOpts rest { o.saw "--format" with format := .json }
  | "--format" :: f :: _, _ => .error s!"unknown format {f}: use text or json"
  | "--fuel" :: n :: rest, o => do parseOpts rest { o.saw "--fuel" with fuel := ← number "--fuel" n }
  | "--max-input" :: n :: rest, o => do
    parseOpts rest { o.saw "--max-input" with maxInput := ← number "--max-input" n }
  | "--count" :: n :: rest, o => do parseOpts rest { o.saw "--count" with count := ← number "--count" n }
  | "--seed" :: n :: rest, o => do parseOpts rest { o.saw "--seed" with seed := ← number "--seed" n }
  | "--depth" :: n :: rest, o => do parseOpts rest { o.saw "--depth" with depth := ← number "--depth" n }
  | "--steps" :: n :: rest, o => do parseOpts rest { o.saw "--steps" with steps := ← number "--steps" n }
  | "--refused" :: rest, o => parseOpts rest { o.saw "--refused" with refused := true }
  | "--invalid" :: rest, o => parseOpts rest { o.saw "--invalid" with invalid := true }
  | "--variants" :: rest, o => parseOpts rest { o.saw "--variants" with variants := true }
  | "--coverage" :: rest, o => parseOpts rest { o.saw "--coverage" with coverage := true }
  | "--out" :: d :: rest, o => parseOpts rest { o.saw "--out" with out := some d }
  | "--all-violations" :: rest, o => parseOpts rest { o.saw "--all-violations" with allViolations := true }
  | "--encoding" :: p :: rest, o =>
    match CBOR.Profile.parse p with
    | .ok P => parseOpts rest { o.saw "--encoding" with encoding := some P }
    | .error e => .error s!"--encoding: {e}"
  | "--hex" :: rest, o => parseOpts rest { o.saw "--hex" with hex := true }
  | "-a" :: rest, o | "--annotate" :: rest, o => parseOpts rest { o.saw "--annotate" with annotate := true }
  | "-h" :: rest, o | "--help" :: rest, o => parseOpts rest { o with help := true }
  | "--" :: rest, o => .ok { o with files := o.files ++ rest.toArray }
  | a :: rest, o =>
    if a.startsWith "-" && a != "-" then
      if ["-r", "--rule", "-c", "--cbor", "--cbor-list", "--format", "--fuel",
          "--count", "--seed", "--depth", "--steps", "--out", "--encoding", "--max-input"].contains a then .error s!"{a} needs a value"
      else .error s!"unknown option {a}"
    else parseOpts rest { o with files := o.files.push a }

/-- The commands, each with the options it takes. -/
def commands : List (String × List String) :=
  [("check", []), ("format", []), ("rules", []),
   ("validate", ["--rule", "--cbor", "--cbor-list", "--hex", "--annotate", "--format", "--encoding",
     "--all-violations", "--fuel", "--max-input"]),
   ("generate", ["--rule", "--count", "--seed", "--depth", "--steps", "--refused", "--invalid",
     "--coverage", "--variants", "--encoding", "--format", "--out", "--fuel",
     "--cbor", "--cbor-list", "--hex", "--max-input"])]

/-- The options of the command `cmd`, given `args`: an option the command
doesn't take is an error. -/
def parseCommand (cmd : String) (args : List String) : Except String Opts := do
  let some takes := commands.lookup cmd | throw s!"unknown command {cmd}"
  let o ← parseOpts args {}
  if o.help then return o
  if let some flag := o.given.find? (!takes.contains ·) then
    throw s!"{cmd} doesn't take {flag}"
  return o

/-- A failure to report, with the exit status to give. -/
structure Failure where
  msg : String
  code : UInt32 := 2

abbrev CliM := ExceptT Failure IO

def failWith {α : Type} (msg : String) (code : UInt32 := 2) : CliM α := throw { msg, code }

def readText (path : String) : CliM String := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok s => pure s
  | .error e => failWith s!"cwtch: can't read {path}: {e}"

partial def readAll (s : IO.FS.Stream) (acc : ByteArray := .empty) : IO ByteArray := do
  let chunk ← s.read 65536
  if chunk.isEmpty then return acc else readAll s (acc ++ chunk)

/-- Parse every file of a schema. -/
def parseAll (files : Array String) : CliM (Array Surface.File) := do
  if files.isEmpty then failWith "cwtch: no schema given (see cwtch --help)"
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

/-- All of `s`, after `acc`, or `none` if that is more than `limit` bytes. -/
partial def readUpTo (s : IO.FS.Stream) (limit : Nat) (acc : ByteArray := .empty) : IO (Option ByteArray) := do
  let chunk ← s.read 65536
  if chunk.isEmpty then return some acc
  let acc := acc ++ chunk
  if acc.size > limit then return none else readUpTo s limit acc

/-- The bytes in `path` (or standard input, for `-`), if there are at most
`maxInput`; otherwise why not. -/
def readInput (path : String) (maxInput : Nat := defaultMaxInput) : IO (Except String ByteArray) := do
  -- `none` if the input is too large: checking it could run out of memory,
  -- which can't be caught.
  let read : IO (Option ByteArray) :=
    if path == "-" then do readUpTo (← IO.getStdin) maxInput
    else do
      if (← System.FilePath.metadata path).byteSize.toNat > maxInput then return none
      return some (← IO.FS.readBinFile path)
  match ← read.toBaseIO with
  | .ok (some raw) => return .ok raw
  | .ok none => return .error s!"it is larger than {maxInput} bytes (--max-input), so it wasn't checked"
  -- The first line: the rest repeats the path.
  | .error e => return .error s!"can't read it: {((toString e).splitOn "\n").head!}"

/-- Check the data in `path` (or standard input, for `-`) against `schema`,
if it is at most `maxInput` bytes. -/
def checkInput (schema : Schema) (path : String) (o : CheckOpts := {})
    (maxInput : Nat := defaultMaxInput) : IO Outcome := do
  match ← readInput path maxInput with
  | .ok raw => return checkBytes schema raw o
  | .error e => return .error e

/-- The inputs named by `--cbor` and `--cbor-list`, in that order. -/
def inputs (o : Opts) : CliM (Array String) := do
  let listed ← match o.cborList with
    | none => pure #[]
    | some src =>
      let fromStdin : IO (Option String) := do pure (String.fromUTF8? (← readAll (← IO.getStdin)))
      let text ← if src == "-" then do
          match ← fromStdin.toBaseIO with
          | .ok (some s) => pure s
          | _ => failWith "cwtch: can't read the list of inputs from standard input"
        else readText src
      pure ((text.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray)
  let all := o.cbor ++ listed
  if all.isEmpty then failWith "cwtch: validate needs --cbor DATA or --cbor-list FILE"
  if (all.filter (· == "-")).size + (if o.cborList == some "-" then 1 else 0) > 1 then
    failWith "cwtch: standard input can only be read once"
  return all

/-- The rule `--rule` names (by default the first), and the schema with it as
the root, if it can be used. -/
def ruleSchema (o : Opts) : CliM (String × Schema) := do
  let r ← resolveAll o.files
  let some root := o.rule <|> r.firstRule? | failWith "cwtch: the schema has no rules"
  match r.schema root with
  | .ok s => return (root, s)
  | .error ds =>
    failWith (s!"cwtch: rule {root} can't be used for validation:\n" ++
      "\n".intercalate (ds.toList.map toString)) 1

def validate (o : Opts) : CliM Unit := do
  let paths ← inputs o
  let (root, schema) ← ruleSchema o
  let mut code : UInt32 := 0
  for path in paths do
    let out ← checkInput schema path
      { hex := o.hex, full := o.annotate, fuel := o.fuel, profile := o.encoding, allViolations := o.allViolations }
      o.maxInput
    match o.format with
    | .json => IO.println (out.toJson path root o.annotate).render
    | .text =>
      if out.isError then IO.eprintln (out.toText path root)
      else
        IO.println (out.toText path root)
        -- Set the next input apart from the tree.
        if (out matches .invalid ..) && paths.size > 1 then IO.println ""
    code := max code out.exitCode
  -- The results are already written; only the exit status is left.
  if code != 0 then throw { msg := "", code }

/-- Bytes in hex, lower case. -/
def hex (b : List UInt8) : String :=
  String.join (b.map CBOR.hexByte)

/-- `n` as five digits or more. -/
def fileNumber (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (5 - s.length) '0') ++ s

/-- Write `bytes` to `path`. -/
def writeOut (path : String) (bytes : List UInt8) : CliM Unit := do
  match ← (IO.FS.writeBinFile path ⟨bytes.toArray⟩).toBaseIO with
  | .ok () => pure ()
  | .error e => failWith s!"cwtch: can't write {path}: {e}"

def makeDir (dir : String) : CliM Unit := do
  match ← (IO.FS.createDirAll dir).toBaseIO with
  | .ok () => pure ()
  | .error e => failWith s!"cwtch: can't create {dir}: {e}"

/-- Rows of text in columns, each as wide as its widest cell. -/
def columns (rows : List (List String)) : List String :=
  let widths := rows.foldl (fun ws r => (r.zipIdx.map fun (c, i) => max c.length (ws.getD i 0))) []
  rows.map fun r =>
    let r := (r.reverse.dropWhile (·.isEmpty)).reverse
    -- The last cell isn't padded, so that lines don't end in spaces.
    let pad (c : String) (i : Nat) : String :=
      if i + 1 == r.length then c else c ++ String.ofList (List.replicate (widths.getD i 0 - c.length) ' ')
    "  ".intercalate (r.zipIdx.map fun (c, i) => pad c i)

/-- `v` as the profile `P?` writes it (or as `encode` does, with none), and the
item as written, if that keeps the rules of the profile and, for `some b`, the
validator's verdict `b`: sorting a map's entries can change which members a
map type picks (ADR 0004), and a near miss that repeats a key breaks a profile
that wants distinct keys. -/
def writeIn (P? : Option CBOR.Profile) (schema : Schema) (fuel : Nat) (want : Option Bool) (v : CBOR) :
    Option (List UInt8 × CBOR) :=
  match P? with
  | none => some (CBOR.encode v, v)
  | some P =>
    let e := P.write v
    if e.wellFormed && CBOR.meets P e &&
        (want.all fun b => checkRoot schema fuel e.forget == some b) then
      some (e.serialize, e.forget)
    else none

/-- What the summary says of values not kept in the profile asked for. -/
def droppedNote (o : Opts) (n : Nat) : String :=
  match o.encoding with
  | some P => if n == 0 then "" else
    s!"; {n} not kept, as written in {P.describe} they {if n == 1 then "doesn't" else "don't"} keep its rules or the verdict"
  | none => ""

/-- `cwtch generate --invalid`. -/
def generateInvalid (o : Opts) (root : String) (schema : Schema) (cfg : Gen.Config) : CliM Unit := do
  let n := NearMiss.nearMisses schema cfg o.seed o.count
  if let some dir := o.out then makeDir dir
  let mut i : Nat := 0
  let mut dropped := 0
  for c in n.cases do
    let c := c.1
    let some (bytes, value) := writeIn o.encoding schema o.fuel (some false) c.value
      | dropped := dropped + 1
    i := i + 1
    let (fp, reason) := (c.failure.1.label, c.failure.2)
    match o.format with
    | .text => IO.println s!"{CBOR.toDiag value}  ({c.kind} at {c.site.path.label}; fails at {fp}: {reason})"
    | .json =>
      IO.println (Json.line ("index", .num i) root "invalid"
        [("hex", some (.str (hex bytes))), ("diag", some (.str (CBOR.toDiag value))),
         ("change", some (.obj [("kind", .str c.kind), ("path", .str c.site.path.label),
           ("target", .str c.site.target.describe)])),
         ("failure", some (failureJson (fp, reason) [("relation", .str c.relation.name)]))]).render
    if let some dir := o.out then writeOut s!"{dir}/{fileNumber i}.cbor" bytes
  let t := n.tally
  let missed := n.missed
  let more := if n.cases.size < o.count then s!" (asked for {o.count})" else ""
  let elsewhere := if t.elsewhere == 0 then "" else
    s!", {t.elsewhere} of them failing at another part than the one changed"
  IO.eprintln (s!"cwtch: {plural n.cases.size "near miss" "near misses"}{more}{elsewhere}, " ++
    s!"from {plural n.from_ "valid value"}; {plural t.tried "change"} tried, {t.absorbed} absorbed " ++
    s!"(still valid), {t.unknown} out of fuel; {plural missed.length "kind"} of change never kept" ++
    (if o.coverage || missed.isEmpty then "" else " (see --coverage)") ++ droppedNote o dropped)
  if o.coverage then
    let rows := n.aims.map fun (a, c) =>
      [if a.rule.isEmpty then "-" else a.rule, a.target, a.kind, toString c.offered, toString c.tried,
       toString c.kept, toString c.absorbed, if 0 < c.tried && c.kept == 0 then "never kept" else ""]
    for l in columns ([["rule", "part", "change", "offered", "tried", "kept", "absorbed", ""]] ++ rows) do
      IO.eprintln l
  if i == 0 then throw { msg := "", code := 1 }

/-- The data given to `cwtch generate --variants` that can be a base: valid
and, with `--encoding`, written in the profile. Each other input is reported
on standard error. Also the bases' paths, how many inputs were skipped, and
whether any had no verdict (unreadable, not CBOR, or out of fuel). -/
def givenBases (o : Opts) (root : String) (schema : Schema) (fuel : Nat) :
    CliM (Array (Variants.Base schema fuel) × Array String × Nat × Bool) := do
  let mut bases : Array (Variants.Base schema fuel) := #[]
  let mut paths : Array String := #[]
  let mut skipped := 0
  let mut noVerdict := false
  for path in ← inputs o do
    let enc := (← readInput path o.maxInput) >>= (cborBytes · o.hex) >>= fun b =>
      (CBOR.decodeEncoded b).mapError (s!"it is not CBOR the validator can read: {·}")
    -- Why the input is skipped, and whether that leaves it with no verdict.
    let (msg, none?) ← match enc with
      | .error e => pure (e, true)
      | .ok e =>
        match Variants.given (S := schema) (fuel := fuel) o.encoding e bases.size with
        | .ok b =>
          bases := bases.push b
          paths := paths.push path
          continue
        | .error .invalid => pure (s!"it doesn't match {root}", false)
        | .error .unwritten =>
          pure (s!"it isn't written as {o.encoding.map (·.describe) |>.getD ""} requires", false)
        | .error .unknown =>
          pure ("the validator ran out of fuel, so there is no verdict (more --fuel may give one)", true)
    IO.eprintln s!"cwtch: {path} skipped: {msg}"
    skipped := skipped + 1
    noVerdict := noVerdict || none?
  return (bases, paths, skipped, noVerdict)

/-- `cwtch generate --variants`: of generated values, or of the data given. -/
def generateVariants (o : Opts) (root : String) (schema : Schema) (cfg : Gen.Config) : CliM Unit := do
  let given := !o.cbor.isEmpty || o.cborList.isSome
  let (r, paths, skipped, noVerdict) ← if given then do
      let (bases, paths, skipped, noVerdict) ← givenBases o root schema cfg.fuel
      pure (Variants.ofBases o.encoding cfg.steps o.seed o.count bases { tally.values := bases.size },
        paths, skipped, noVerdict)
    else pure (Variants.variants schema cfg o.encoding o.seed o.count, #[], 0, false)
  if let some dir := o.out then makeDir dir
  for (c, i) in r.cases.toList.zipIdx 1 do
    let c := c.1
    let e := c.variant.encoded
    let bytes := e.serialize
    let place := CBOR.pathLabel c.variant.path
    match o.format with
    | .text =>
      let why := match c.broken with
        | some (_, v) => s!"breaks {v}"
        | none => s!"meets {", ".intercalate c.meets}"
      let src := if given then s!" in {paths[c.source]!}" else ""
      IO.println s!"{e.toDiag}  ({c.variant.change.name} at {place}{src}; {why})"
    | .json =>
      IO.println (Json.line ("index", .num i) root "valid"
        [("file", if given then some (.str paths[c.source]!) else none),
         ("hex", some (.str (hex bytes))), ("diag", some (.str e.toDiag)),
         ("change", some (.obj [("kind", .str c.variant.change.name), ("path", .str place),
           ("keeps", .bool c.keeps)])),
         ("profiles", some (.arr (c.meets.map .str))),
         ("profile", o.encoding.map (.str ·.describe)),
         ("breaks", c.broken.map fun (n, v) => v.toJson (CBOR.pathLabel v.path) (rule := n))]).render
    if let some dir := o.out then writeOut s!"{dir}/{fileNumber i}.cbor" bytes
  let t := r.tally
  let more := if r.cases.size < o.count then s!" (asked for {o.count})" else ""
  let what := if o.encoding.isSome then plural r.cases.size "encoding near miss" "encoding near misses"
    else plural r.cases.size "encoding variant"
  let unwritable := match o.encoding with
    | some P => if t.unwritable == 0 then "" else
      s!" ({t.unwritable} more not written in {P.describe}: a key twice, or a verdict that sorting changes)"
    | none => ""
  let rules := match o.encoding with
    | some P => s!", {t.rules} breaking no rule of {P.describe} or more than one"
    | none => ""
  let from_ := if given then
      plural t.values "input" ++ (if skipped == 0 then "" else s!" ({skipped} more skipped)")
    else plural t.values "valid value"
  IO.eprintln (s!"cwtch: {what}{more}, from {from_}{unwritable}; " ++
    s!"{plural t.tried "variant"} tried, {t.verdict} no longer valid{rules}")
  if noVerdict then throw { msg := "", code := 2 }
  if r.cases.isEmpty then throw { msg := "", code := 1 }

def generate (o : Opts) : CliM Unit := do
  let (root, schema) ← ruleSchema o
  let cfg : Gen.Config := { depth := o.depth, steps := o.steps, fuel := o.fuel }
  let given := !o.cbor.isEmpty || o.cborList.isSome
  if given && !o.variants then failWith "cwtch: --cbor and --cbor-list go with --variants"
  if !given && (o.hex || o.given.contains "--max-input") then
    failWith "cwtch: --hex and --max-input go with --cbor or --cbor-list"
  if o.variants then
    if o.refused || o.invalid then failWith "cwtch: --variants goes with neither --refused nor --invalid"
    if o.coverage then failWith "cwtch: --coverage goes with --invalid"
    return ← generateVariants o root schema cfg
  if o.invalid then
    if o.refused then failWith "cwtch: --refused and --invalid don't go together"
    return ← generateInvalid o root schema cfg
  if o.coverage then failWith "cwtch: --coverage goes with --invalid"
  let g := Gen.generate schema cfg o.seed o.count
  if let some dir := o.out then makeDir (if o.refused then s!"{dir}/refused" else dir)
  let emit (i : Nat) (bytes : List UInt8) (v : CBOR) (refused : Bool) : CliM Unit := do
    let failure := if refused then (annotate schema v o.fuel).firstFailure else none
    match o.format with
    | .text =>
      let why := match failure with | some (p, m) => s!"  (refused at {p}: {m})" | none => ""
      IO.println s!"{if refused then "refused: " else ""}{CBOR.toDiag v}{why}"
    | .json =>
      IO.println (Json.line ("index", .num i) root (if refused then "refused" else "valid")
        [("hex", some (.str (hex bytes))), ("diag", some (.str (CBOR.toDiag v))),
         ("failure", failure.map (failureJson ·))]).render
    if let some dir := o.out then
      writeOut s!"{dir}/{if refused then "refused/" else ""}{fileNumber i}.cbor" bytes
  let mut kept := 0
  let mut dropped := 0
  for v in g.valid do
    match writeIn o.encoding schema o.fuel (some true) v.1 with
    | some (bytes, w) => kept := kept + 1; emit kept bytes w false
    | none => dropped := dropped + 1
  if o.refused then
    for (v, i) in g.refused.toList.zipIdx 1 do
      if let some (bytes, w) := writeIn o.encoding schema o.fuel none v then emit i bytes w true
  let more := if g.valid.size < o.count then
      if g.outOfSteps == 0 then
        s!" (asked for {o.count}: the rule may have fewer values, or need more --depth)"
      else
        let depth := if g.outOfDepth == 0 then "" else s!", {g.outOfDepth} out of depth"
        s!" (asked for {o.count}: {g.outOfSteps} attempts ran out of steps{depth}; " ++
          s!"the rule may need more --steps)"
    else ""
  IO.eprintln (s!"cwtch: {kept} valid{more}; {g.refused.size} refused by the validator, " ++
    s!"{g.unknown.size} out of fuel, {g.failed} attempts built nothing" ++ droppedNote o dropped)
  if kept == 0 then throw { msg := "", code := 1 }

def run (args : List String) : CliM Unit := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => IO.println usage
  | ["--version"] | ["version"] => IO.println s!"cwtch {version}"
  | cmd :: rest =>
    let o ← match parseCommand cmd rest with
      | .ok o => pure o
      | .error e => failWith s!"cwtch: {e} (see cwtch --help)"
    if o.help then
      IO.println usage
      return
    match cmd with
    | "check" => check o
    | "format" => format o
    | "rules" => rules o
    | "validate" => validate o
    | "generate" => generate o
    | _ => failWith s!"cwtch: unknown command {cmd} (see cwtch --help)"

/-- The exit status when standard output is closed before everything is
written (`cwtch validate … | head`): what a SIGPIPE would give, without the
message. -/
def brokenPipe : UInt32 := 141

def main (args : List String) : IO UInt32 := do
  try
    match ← (run args).run with
    | .ok () => return 0
    | .error f =>
      unless f.msg.isEmpty do IO.eprintln f.msg
      return f.code
  catch
    | .resourceVanished .. => return brokenPipe
    | e => throw e

end Cwtch.Cli
