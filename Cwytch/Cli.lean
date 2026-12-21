import Cwytch.Parse
import Cwytch.Format
import Cwytch.Resolve
import Cwytch.Load
import Cwytch.Validator
import Cwytch.CBOR.Decode
import Cwytch.Explain
import Cwytch.Json
import Cwytch.Generate
import Cwytch.NearMiss
import Cwytch.Strict
import Cwytch.CBOR.Write
import Cwytch.Variants

/-!
# The `cwytch` command

```
cwytch check    SCHEMA...
cwytch format   SCHEMA...
cwytch rules    SCHEMA...
cwytch validate [--rule NAME] [--hex] [--annotate] [--format text|json]
                [--encoding PROFILE [--all-violations]] (--cbor DATA)...
                [--cbor-list FILE] SCHEMA...
cwytch generate [--rule NAME] [--count N] [--seed N] [--depth N] [--refused]
                [--invalid [--coverage]] [--variants] [--encoding PROFILE]
                [--format text|json] [--out DIR] SCHEMA...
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
  cwytch validate [--rule NAME] [--hex] [--annotate] [--format text|json]
                  [--encoding PROFILE [--all-violations]] (--cbor DATA)...
                  [--cbor-list FILE] SCHEMA...
                              Check CBOR data against a rule (by default the
                              first rule of the schema). If it doesn't match,
                              show where and why, on the parts of the data
                              that failed. Each input is checked in turn
                              against the same schema.
  cwytch generate [--rule NAME] [--count N] [--seed N] [--depth N] [--refused]
                  [--invalid [--coverage]] [--variants] [--encoding PROFILE]
                  [--format text|json] [--out DIR] SCHEMA...
                              Generate data that matches a rule, at random
                              from a seed: the same seed gives the same data.
                              With --invalid, data that doesn't: valid data
                              with one thing changed. With --variants, valid
                              data written another way.
  cwytch help | --help        Show this message.
  cwytch --version            Show the version.

A schema may be split over several files; they are read as one, in order.

Options:
  -r, --rule NAME   The rule to check data against.
  -c, --cbor FILE   CBOR data to check, or - for standard input. May be given
                    more than once.
      --cbor-list FILE
                    A file naming CBOR data to check, one path per line, or -
                    for standard input.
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
                    256). Deeply nested data may need more; a run that
                    gives up has no verdict (result unknown, exit status 2),
                    and more fuel never changes a verdict.

Options for generate:
      --count N     How many different values to generate (default 10).
      --seed N      The seed (default 0).
      --depth N     How deep values may nest, counting each step down the
                    schema (default 48).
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
                    as written, it keeps the rules of P (its keys may repeat)
                    and gets the same verdict: sorting a map's entries can
                    change which members a map type picks.
      --out DIR     Also write each value to DIR/NNNNN.cbor (refused ones to
                    DIR/refused/NNNNN.cbor).
  -r and --fuel are as for validate. A summary goes to standard error. Exit
  status 1 if no value was generated.

Exit status: 0 for success, 1 if a schema has errors or data is not valid
(or not written as --encoding asks),
2 if an input couldn't be read or got no verdict (with several inputs, the
others are still checked).

Not everything in RFC 8610 is supported yet; `check` and `rules` say what
isn't. `format` keeps comments before and after rules and group entries, and
moves comments from elsewhere to the nearest of those places."

inductive OutFormat where
  | text
  | json
  deriving BEq

structure Opts where
  rule : Option String := none
  cbor : Array String := #[]
  cborList : Option String := none
  hex : Bool := false
  annotate : Bool := false
  format : OutFormat := .text
  fuel : Nat := defaultFuel
  count : Nat := 10
  seed : Nat := 0
  depth : Nat := 48
  refused : Bool := false
  invalid : Bool := false
  variants : Bool := false
  coverage : Bool := false
  out : Option String := none
  encoding : Option CBOR.Profile := none
  allViolations : Bool := false
  files : Array String := #[]

/-- The value of a numeric option. -/
def number (flag n : String) : Except String Nat :=
  match n.toNat? with
  | some k => .ok k
  | none => .error s!"{flag} needs a number, not {n}"

def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "-r" :: n :: rest, o | "--rule" :: n :: rest, o => parseOpts rest { o with rule := some n }
  | "-c" :: f :: rest, o | "--cbor" :: f :: rest, o => parseOpts rest { o with cbor := o.cbor.push f }
  | "--cbor-list" :: f :: rest, o => parseOpts rest { o with cborList := some f }
  | "--format" :: "text" :: rest, o => parseOpts rest { o with format := .text }
  | "--format" :: "json" :: rest, o => parseOpts rest { o with format := .json }
  | "--format" :: f :: _, _ => .error s!"unknown format {f}: use text or json"
  | "--fuel" :: n :: rest, o => do parseOpts rest { o with fuel := ← number "--fuel" n }
  | "--count" :: n :: rest, o => do parseOpts rest { o with count := ← number "--count" n }
  | "--seed" :: n :: rest, o => do parseOpts rest { o with seed := ← number "--seed" n }
  | "--depth" :: n :: rest, o => do parseOpts rest { o with depth := ← number "--depth" n }
  | "--refused" :: rest, o => parseOpts rest { o with refused := true }
  | "--invalid" :: rest, o => parseOpts rest { o with invalid := true }
  | "--variants" :: rest, o => parseOpts rest { o with variants := true }
  | "--coverage" :: rest, o => parseOpts rest { o with coverage := true }
  | "--out" :: d :: rest, o => parseOpts rest { o with out := some d }
  | "--all-violations" :: rest, o => parseOpts rest { o with allViolations := true }
  | "--encoding" :: p :: rest, o =>
    match CBOR.Profile.parse p with
    | .ok P => parseOpts rest { o with encoding := some P }
    | .error e => .error s!"--encoding: {e}"
  | "--hex" :: rest, o => parseOpts rest { o with hex := true }
  | "-a" :: rest, o | "--annotate" :: rest, o => parseOpts rest { o with annotate := true }
  | "--" :: rest, o => .ok { o with files := o.files ++ rest.toArray }
  | a :: rest, o =>
    if a.startsWith "-" && a != "-" then
      if ["-r", "--rule", "-c", "--cbor", "--cbor-list", "--format", "--fuel",
          "--count", "--seed", "--depth", "--out", "--encoding"].contains a then .error s!"{a} needs a value"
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

/-- What checking one input gave. -/
inductive Outcome where
  /-- It matches; the tree, if asked for. -/
  | valid (tree : Option Annot)
  /-- It doesn't match: the first failure (path and reason), and the tree. -/
  | invalid (failure : Option (String × String)) (tree : Annot)
  /-- Its encoding breaks a rule of the profile asked for: where, and what the
  schema says (`none` for no verdict), with the first failure if it doesn't match. -/
  | encoding (profile : String) (f : Strict.EncodingFailure) (schema : Option Bool)
    (failure : Option (String × String))
    -- With `--all-violations`: every part that breaks a rule, `f` first.
    (all : List Strict.EncodingFailure)
  /-- The validator ran out of fuel, so there is no verdict: more fuel may give one. -/
  | unknown
  /-- It couldn't be read as CBOR, so there is no verdict. -/
  | error (msg : String)

/-- Check the data in `path` (or standard input, for `-`) against `schema`,
within `fuel`. `full` keeps the whole tree; otherwise an invalid one is pruned
to its failures. -/
def checkInput (schema : Schema) (hex full : Bool) (path : String) (fuel := defaultFuel)
    (profile : Option CBOR.Profile := none) (allViolations := false) : IO Outcome := do
  let read : IO ByteArray := if path == "-" then do readAll (← IO.getStdin) else IO.FS.readBinFile path
  let raw ← match ← read.toBaseIO with
    | .ok b => pure b
    -- The first line: the rest repeats the path.
    | .error e => return .error s!"can't read it: {((toString e).splitOn "\n").head!}"
  let some bytes := cborBytes raw hex | return .error "it is not hex"
  match CBOR.decodeEncoded bytes with
  | .error e => return .error s!"it is not CBOR the validator can read: {e}"
  | .ok enc =>
    let v := enc.forget
    let verdict := checkTy schema fuel (.ref schema.root []) v
    -- The encoding of the data, then of the CBOR its byte strings hold.
    let bad := match profile with
      | some P => Strict.failures P schema enc (verdict == some true) allViolations fuel
      | none => []
    if let f :: _ := bad then
      let failure := if verdict == some false then (annotate schema v fuel).firstFailure else none
      return .encoding (profile.map (·.describe) |>.getD "") f verdict failure (if allViolations then bad else [])
    match verdict with
    | some true => return .valid (if full then some (annotate schema v fuel) else none)
    | some false =>
      let a := annotate schema v fuel
      return .invalid a.firstFailure (if full then a else a.prune)
    | none => return .unknown

/-- One input's outcome as a line of JSON Lines, with its tree if `full`. -/
def Outcome.toJson (path root : String) (full : Bool) : Outcome → Json
  | .valid tree =>
    Json.objOpt [("file", some (.str path)), ("rule", some (.str root)), ("result", some (.str "valid")),
      ("tree", tree.map Annot.toJson)]
  | .invalid failure tree =>
    Json.objOpt [("file", some (.str path)), ("rule", some (.str root)), ("result", some (.str "invalid")),
      ("failure", failure.map fun (p, m) => .obj [("path", .str p), ("reason", .str m)]),
      ("tree", if full then some tree.toJson else none)]
  | .encoding profile f schema failure all =>
    let violation (f : Strict.EncodingFailure) (part : Bool) : Json :=
      Json.objOpt [("rule", some (.str f.violation.rule.name)),
        ("path", some (.str f.location)), ("embedded", f.embedded.map .str),
        ("offset", some (.num f.violation.offset)), ("detail", some (.str f.violation.detail)),
        ("part", if part then f.part.get.map .str else none)]
    Json.objOpt [("file", some (.str path)), ("rule", some (.str root)), ("result", some (.str "encoding")),
      ("profile", some (.str profile)),
      ("encoding", some (violation f true)),
      ("violations", if all.isEmpty then none else some (.arr (all.map (violation · false)))),
      ("schema", some (.str (match schema with
        | some true => "valid" | some false => "invalid" | none => "unknown"))),
      ("failure", failure.map fun (p, m) => .obj [("path", .str p), ("reason", .str m)])]
  | .unknown =>
    .obj [("file", .str path), ("rule", .str root), ("result", .str "unknown"),
      ("error", .str outOfFuelMsg)]
  | .error msg =>
    .obj [("file", .str path), ("rule", .str root), ("result", .str "error"), ("error", .str msg)]

/-- The inputs named by `--cbor` and `--cbor-list`, in that order. -/
def inputs (o : Opts) : CliM (Array String) := do
  let listed ← match o.cborList with
    | none => pure #[]
    | some src =>
      let fromStdin : IO (Option String) := do pure (String.fromUTF8? (← readAll (← IO.getStdin)))
      let text ← if src == "-" then do
          match ← fromStdin.toBaseIO with
          | .ok (some s) => pure s
          | _ => failWith "cwytch: can't read the list of inputs from standard input"
        else readText src
      pure ((text.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray)
  let all := o.cbor ++ listed
  if all.isEmpty then failWith "cwytch: validate needs --cbor DATA or --cbor-list FILE"
  if (all.filter (· == "-")).size + (if o.cborList == some "-" then 1 else 0) > 1 then
    failWith "cwytch: standard input can only be read once"
  return all

/-- The rule `--rule` names (by default the first), and the schema with it as
the root, if it can be used. -/
def ruleSchema (o : Opts) : CliM (String × Schema) := do
  let r ← resolveAll o.files
  let some root := o.rule <|> r.firstRule? | failWith "cwytch: the schema has no rules"
  match r.schema root with
  | .ok s => return (root, s)
  | .error ds =>
    failWith (s!"cwytch: rule {root} can't be used for validation:\n" ++
      "\n".intercalate (ds.toList.map toString)) 1

def validate (o : Opts) : CliM Unit := do
  let paths ← inputs o
  let (root, schema) ← ruleSchema o
  let mut code : UInt32 := 0
  for path in paths do
    let out ← checkInput schema o.hex o.annotate path o.fuel o.encoding o.allViolations
    match o.format with
    | .json => IO.println (out.toJson path root o.annotate).render
    | .text =>
      match out with
      | .valid tree =>
        IO.println s!"valid: {path} matches {root}"
        if let some t := tree then IO.println t.render
      | .invalid failure tree =>
        let first := match failure with
          | some (p, m) => s!"\n  at {p}: {m}"
          | none => ""
        IO.println s!"invalid: {path} does not match {root}{first}\n\n{tree.render}"
        -- Set the next input apart from the tree.
        if paths.size > 1 then IO.println ""
      | .encoding profile f schema failure all =>
        let v := f.violation
        let place := match f.embedded with
          | some p => s!"in the CBOR in the byte string at {p}, byte {v.offset} of it"
          | none => s!"byte {v.offset}"
        IO.println s!"encoding: {path} isn't written as {profile} requires\n  {place}, at {f.location}: {v.detail} ({v.rule.name})"
        if let some part := f.part.get then IO.println s!"  the part: {shorten part 70}"
        if all.length > 1 then
          IO.println s!"  and {all.length - 1} more:"
          for g in all.drop 1 do
            let w := g.violation
            let place := match g.embedded with
              | some _ => s!"in embedded CBOR, byte {w.offset}"
              | none => s!"byte {w.offset}"
            IO.println s!"    {place}, at {g.location}: {w.detail} ({w.rule.name})"
        IO.println (match schema, failure with
          | some true, _ => s!"  apart from that, it matches {root}"
          | some false, some (p, m) => s!"  it doesn't match {root} either: at {p}: {m}"
          | some false, none => s!"  it doesn't match {root} either"
          | none, _ => s!"  no verdict on whether it matches {root}: {outOfFuelMsg}")
      | .unknown => IO.eprintln s!"cwytch: {path}: no verdict: {outOfFuelMsg} (try more --fuel)"
      | .error msg => IO.eprintln s!"cwytch: {path}: {msg}"
    code := max code (match out with | .valid _ => 0 | .invalid .. | .encoding .. => 1 | _ => 2)
  -- The results are already written; only the exit status is left.
  if code != 0 then throw { msg := "", code }

/-- Bytes in hex, lower case. -/
def hex (b : List UInt8) : String :=
  let digit (n : UInt8) : Char := "0123456789abcdef".toList[n.toNat]!
  String.ofList (b.flatMap fun x => [digit (x / 16), digit (x % 16)])

/-- `n` as five digits or more. -/
def fileNumber (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (5 - s.length) '0') ++ s

/-- Write `bytes` to `path`. -/
def writeOut (path : String) (bytes : List UInt8) : CliM Unit := do
  match ← (IO.FS.writeBinFile path ⟨bytes.toArray⟩).toBaseIO with
  | .ok () => pure ()
  | .error e => failWith s!"cwytch: can't write {path}: {e}"

def makeDir (dir : String) : CliM Unit := do
  match ← (IO.FS.createDirAll dir).toBaseIO with
  | .ok () => pure ()
  | .error e => failWith s!"cwytch: can't create {dir}: {e}"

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
map type picks (ADR 0004), and a key may repeat. -/
def writeIn (P? : Option CBOR.Profile) (schema : Schema) (fuel : Nat) (want : Option Bool) (v : CBOR) :
    Option (List UInt8 × CBOR) :=
  match P? with
  | none => some (CBOR.encode v, v)
  | some P =>
    let e := P.write v
    if e.wellFormed && CBOR.meets P e &&
        (want.all fun b => checkTy schema fuel (.ref schema.root []) e.forget == some b) then
      some (e.serialize, e.forget)
    else none

/-- What the summary says of values not kept in the profile asked for. -/
def droppedNote (o : Opts) (n : Nat) : String :=
  match o.encoding with
  | some P => if n == 0 then "" else
    s!"; {n} not kept, as written in {P.describe} they {if n == 1 then "doesn't" else "don't"} keep its rules or the verdict"
  | none => ""

/-- `cwytch generate --invalid`. -/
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
    let (fp, reason) := c.failure
    match o.format with
    | .text => IO.println s!"{CBOR.toDiag value}  ({c.kind} at {c.site.path.label}; fails at {fp}: {reason})"
    | .json =>
      IO.println (Json.obj [("index", .num i), ("rule", .str root), ("result", .str "invalid"),
        ("hex", .str (hex bytes)), ("diag", .str (CBOR.toDiag value)),
        ("change", .obj [("kind", .str c.kind), ("path", .str c.site.path.label),
          ("target", .str c.site.target.describe)]),
        ("failure", .obj [("path", .str fp), ("reason", .str reason), ("relation", .str c.relation.name)])]).render
    if let some dir := o.out then writeOut s!"{dir}/{fileNumber i}.cbor" bytes
  let t := n.tally
  let missed := n.missed
  let more := if n.cases.size < o.count then s!" (asked for {o.count})" else ""
  let elsewhere := if t.elsewhere == 0 then "" else
    s!", {t.elsewhere} of them failing at another part than the one changed"
  IO.eprintln (s!"cwytch: {plural n.cases.size "near miss" "near misses"}{more}{elsewhere}, " ++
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

/-- `cwytch generate --variants`. -/
def generateVariants (o : Opts) (root : String) (schema : Schema) (cfg : Gen.Config) : CliM Unit := do
  let r := Variants.variants schema cfg o.encoding o.seed o.count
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
      IO.println s!"{e.toDiag}  ({c.variant.change.name} at {place}; {why})"
    | .json =>
      IO.println (Json.objOpt [("index", some (.num i)), ("rule", some (.str root)),
        ("result", some (.str "valid")), ("hex", some (.str (hex bytes))), ("diag", some (.str e.toDiag)),
        ("change", some (.obj [("kind", .str c.variant.change.name), ("path", .str place),
          ("keeps", .bool c.keeps)])),
        ("profiles", some (.arr (c.meets.map .str))),
        ("profile", o.encoding.map (.str ·.describe)),
        ("breaks", c.broken.map fun (n, v) => .obj [("rule", .str n), ("path", .str (CBOR.pathLabel v.path)),
          ("offset", .num v.offset), ("detail", .str v.detail)])]).render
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
  IO.eprintln (s!"cwytch: {what}{more}, from {plural t.values "valid value"}{unwritable}; " ++
    s!"{plural t.tried "variant"} tried, {t.verdict} no longer valid{rules}")
  if r.cases.isEmpty then throw { msg := "", code := 1 }

def generate (o : Opts) : CliM Unit := do
  let (root, schema) ← ruleSchema o
  let cfg : Gen.Config := { depth := o.depth, fuel := o.fuel }
  if o.variants then
    if o.refused || o.invalid then failWith "cwytch: --variants goes with neither --refused nor --invalid"
    if o.coverage then failWith "cwytch: --coverage goes with --invalid"
    return ← generateVariants o root schema cfg
  if o.invalid then
    if o.refused then failWith "cwytch: --refused and --invalid don't go together"
    return ← generateInvalid o root schema cfg
  if o.coverage then failWith "cwytch: --coverage goes with --invalid"
  let g := Gen.generate schema cfg o.seed o.count
  if let some dir := o.out then makeDir (if o.refused then s!"{dir}/refused" else dir)
  let emit (i : Nat) (bytes : List UInt8) (v : CBOR) (refused : Bool) : CliM Unit := do
    let failure := if refused then (annotate schema v o.fuel).firstFailure else none
    match o.format with
    | .text =>
      let why := match failure with | some (p, m) => s!"  (refused at {p}: {m})" | none => ""
      IO.println s!"{if refused then "refused: " else ""}{CBOR.toDiag v}{why}"
    | .json =>
      IO.println (Json.objOpt [("index", some (.num i)), ("rule", some (.str root)),
        ("result", some (.str (if refused then "refused" else "valid"))),
        ("hex", some (.str (hex bytes))), ("diag", some (.str (CBOR.toDiag v))),
        ("failure", failure.map fun (p, m) => .obj [("path", .str p), ("reason", .str m)])]).render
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
      s!" (asked for {o.count}: the rule may have fewer values, or need more --depth)" else ""
  IO.eprintln (s!"cwytch: {kept} valid{more}; {g.refused.size} refused by the validator, " ++
    s!"{g.unknown.size} out of fuel, {g.failed} attempts built nothing" ++ droppedNote o dropped)
  if kept == 0 then throw { msg := "", code := 1 }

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
    | "generate" => generate o
    | _ => failWith s!"cwytch: unknown command {cmd} (see cwytch --help)"

def main (args : List String) : IO UInt32 := do
  match ← (run args).run with
  | .ok () => return 0
  | .error f =>
    unless f.msg.isEmpty do IO.eprintln f.msg
    return f.code

end Cwytch.Cli
