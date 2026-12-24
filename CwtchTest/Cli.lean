import CwtchTest.Util

/-!
# The command line: options, JSON output, checking many inputs

Lake runs this from the repository's root, so the files under `example/` can
be read.
-/

open Cwtch Cwtch.Cli CwtchTest

namespace CliTest

/-! ## JSON -/

#guard Json.quote "a \"b\"\\\n\t" == "\"a \\\"b\\\"\\\\\\n\\t\""
#guard Json.quote "\x01é" == "\"\\u0001é\""
#guard (Json.obj [("a", .arr [.num 1, .num (-2), .null]), ("b", .bool true)]).render ==
  "{\"a\":[1,-2,null],\"b\":true}"
#guard (Json.objOpt [("a", some (.str "x")), ("b", none)]).render == "{\"a\":\"x\"}"

/-! ## Options -/

/-- The inputs, the list file and whether the format is JSON, or the error. -/
def opts (args : List String) : String :=
  match parseOpts args {} with
  | .ok o => s!"{o.cbor} {o.cborList} {o.format == .json}"
  | .error e => e

#guard opts ["--cbor", "a", "-c", "b", "--cbor-list", "l", "--format", "json", "s.cddl"] ==
  "#[a, b] (some l) true"
#guard opts ["--format", "xml"] == "unknown format xml: use text or json"
#guard opts ["--cbor-list"] == "--cbor-list needs a value"
#guard (match parseOpts ["--fuel", "4096"] {} with | .ok o => o.fuel | .error _ => 0) == 4096
#guard opts ["--fuel", "lots"] == "--fuel needs a number, not lots"
#guard (match parseOpts ["--count", "3", "--seed", "9", "--depth", "20", "--refused", "--out", "d"] {} with
  | .ok o => (o.count, o.seed, o.depth, o.refused, o.out) == (3, 9, 20, true, some "d")
  | .error _ => false)
#guard opts ["--seed"] == "--seed needs a value"

/-! ## Each command takes only its own options -/

/-- The files, or the error, for the command `cmd` with `args`. -/
def command (cmd : String) (args : List String) : String :=
  match parseCommand cmd args with
  | .ok o => if o.help then "help" else s!"{o.files}"
  | .error e => e

#guard command "validate" ["--count", "3", "--invalid", "s.cddl"] == "validate doesn't take --count"
#guard command "generate" ["--annotate", "s.cddl"] == "generate doesn't take --annotate"
#guard command "check" ["-r", "a", "s.cddl"] == "check doesn't take --rule"
#guard command "rules" ["--fuel", "9", "s.cddl"] == "rules doesn't take --fuel"
#guard command "format" ["a.cddl", "--", "--hex"] == "#[a.cddl, --hex]"
#guard command "frobnicate" ["s.cddl"] == "unknown command frobnicate"
#guard command "validate" ["-r", "a", "-c", "d", "--cbor-list", "l", "--hex", "-a", "--format", "json",
  "--encoding", "preferred", "--all-violations", "--fuel", "9", "s.cddl"] == "#[s.cddl]"
#guard command "generate" ["-r", "a", "--count", "1", "--seed", "2", "--depth", "3", "--refused",
  "--invalid", "--coverage", "--variants", "--encoding", "preferred", "--format", "json", "--out", "d",
  "--fuel", "9", "--cbor", "d", "--cbor-list", "l", "--hex", "--max-input", "9", "s.cddl"] == "#[s.cddl]"
-- --help after a command shows the help, whatever other options are given.
#guard command "validate" ["--help"] == "help"
#guard command "generate" ["--hex", "-h"] == "help"
#guard command "check" ["s.cddl", "--help"] == "help"

/-! ## Generating -/

#guard hex [0x00, 0x0f, 0xa5, 0xff] == "000fa5ff"
#guard fileNumber 7 == "00007" && fileNumber 123456 == "123456"
#guard (match parseOpts ["--invalid", "--coverage"] {} with
  | .ok o => o.invalid && o.coverage
  | .error _ => false)
#guard columns [["a", "bb", "c"], ["ccc", "d", ""]] == ["a    bb  c", "ccc  d"]

/-! ## Checking inputs, as JSON Lines -/

/-- The outcome for the bytes of `example/{file}`, as a line of JSON. -/
def line (S : Schema) (hex : Bool) (file : String) (fuel := defaultFuel) : IO String := do
  let raw ← IO.FS.readBinFile s!"example/{file}"
  return ((checkBytes S raw { hex, fuel }).toJson file "person" false).render

#eval show IO Unit from do
  let .ok S := schemaOfText (← IO.FS.readFile "example/person.cddl")
    | throw (IO.userError "person.cddl doesn't give a schema")
  expect (← line S false "person-valid.cbor")
    r#"{"file":"person-valid.cbor","rule":"person","result":"valid"}"#
  expect (← line S true "person-valid.hex")
    r#"{"file":"person-valid.hex","rule":"person","result":"valid"}"#
  expect (← line S false "person-bad-age.cbor")
    (r#"{"file":"person-bad-age.cbor","rule":"person","result":"invalid","# ++
      r#""failure":{"path":"$[\"age\"]","reason":"expected 0..150"}}"#)
  -- No verdict: the input isn't hex, or isn't there.
  expect (← line S true "person.cddl")
    r#"{"file":"person.cddl","rule":"person","result":"error","error":"it is not hex: ';' at byte 0 is not a hex digit"}"#
  -- No verdict: the validator ran out of fuel, which is not a rejection.
  expect (← line S false "person-valid.cbor" (fuel := 1))
    (r#"{"file":"person-valid.cbor","rule":"person","result":"unknown","# ++
      r#""error":""# ++ outOfFuelMsg ++ r#""}"#)
  let missing := ((← checkInput S "example/no-such-file.cbor").toJson "no-such-file.cbor" "person" false).render
  unless (missing.splitOn r#""result":"error","error":"can't read it: "#).length == 2 do
    throw (IO.userError s!"unexpected: {missing}")
  -- No verdict: the input is larger than `--max-input`.
  let large ← checkInput S "example/person-valid.cbor" (maxInput := 4)
  expect (large.toJson "person-valid.cbor" "person" false).render
    (r#"{"file":"person-valid.cbor","rule":"person","result":"error","# ++
      r#""error":"it is larger than 4 bytes (--max-input), so it wasn't checked"}"#)
  unless large.exitCode == 2 do throw (IO.userError "--max-input: exit status not 2")

#guard (match parseOpts ["--max-input", "10"] {} with
  | .ok o => o.maxInput == 10
  | .error _ => false)
#guard opts ["--max-input"] == "--max-input needs a value"

/-! ## Checking how inputs are written (`--encoding`) -/

#guard (match parseOpts ["--encoding", "deterministic"] {} with
  | .ok o => o.encoding == some .deterministic
  | .error _ => false)
#guard opts ["--encoding", "tidy"] ==
  "--encoding: unknown profile or rule tidy: use one of well-formed, preferred, deterministic, " ++
    "canonical-7049, definite-lengths, shortest-arguments, shortest-floats, bytewise-keys, " ++
    "length-first-keys, distinct-keys"
#guard opts ["--encoding"] == "--encoding needs a value"

def strictLine (spec rule file : String) (hex : Bool) (P : CBOR.Profile) : IO String := do
  let .ok S := schemaOfText (← IO.FS.readFile s!"example/{spec}")
    | throw (IO.userError s!"{spec} doesn't give a schema")
  let raw ← IO.FS.readBinFile s!"example/{file}"
  return ((checkBytes S raw { hex, profile := some P }).toJson file rule false).render

#eval show IO Unit from do
  -- The map has an indefinite length, which preferred serialization doesn't allow.
  expect (← strictLine "person.cddl" "person" "person-indefinite.hex" true .preferred)
    (r#"{"file":"person-indefinite.hex","rule":"person","result":"encoding","# ++
      r#""profile":"preferred","encoding":{"rule":"definite lengths","path":"$","# ++
      r#""offset":0,"detail":"a map has an indefinite length","part":"# ++
      r#""{_ \"name\": \"Ada\", \"age\": 36, \"phones\": [[\"work\", "# ++
      r#"\"555-0100\"]], \"nickname\": \"Countess\"}"},"schema":"valid"}"#)
  expect (← strictLine "person.cddl" "person" "person-indefinite.hex" true .wellFormed)
    r#"{"file":"person-indefinite.hex","rule":"person","result":"valid"}"#
  -- The keys of the message inside the payload aren't sorted.
  expect (← strictLine "envelope.cddl" "envelope" "envelope-unsorted.cbor" false .preferred)
    r#"{"file":"envelope-unsorted.cbor","rule":"envelope","result":"valid"}"#
  expect (← strictLine "envelope.cddl" "envelope" "envelope-unsorted.cbor" false .deterministic)
    (r#"{"file":"envelope-unsorted.cbor","rule":"envelope","result":"encoding","# ++
      r#""profile":"deterministic","encoding":{"rule":"bytewise key order","# ++
      r#""path":"$[0]#6.24<cbor>","embedded":"$[0]#6.24","offset":0,"# ++
      r#""detail":"the key 1 (entry 1) comes after 2, but sorts before it","# ++
      r#""part":"{2: \"hello\", 1: 7}"},"schema":"valid"}"#)
  -- Not written as asked, and not valid either.
  expect (← strictLine "person.cddl" "person" "person-bad-age.cbor" false .deterministic)
    (r#"{"file":"person-bad-age.cbor","rule":"person","result":"encoding","# ++
      r#""profile":"deterministic","encoding":{"rule":"bytewise key order","path":"$","# ++
      r#""offset":0,"detail":"the key \"age\" (entry 1) comes after \"name\", but sorts "# ++
      r#"before it","part":"{\"name\": \"Ada\", \"age\": 200}"},"schema":"invalid","# ++
      r#""failure":{"path":"$[\"age\"]","reason":"expected 0..150"}}"#)

-- The path of a part in embedded CBOR is the byte string's, then the part's,
-- with keys in full throughout: here the key is longer than a label shows.
#guard
  let key : CBOR := .text "a-rather-long-key-that-shares-a-prefix-1"
  let S := schema "m = {* tstr => bstr .cbor {* int => int}}" "m"
  -- The embedded map's keys, 2 then 1, aren't in bytewise order.
  let v : CBOR := .map [(key, .bytes (CBOR.encode (.map [(2, 0), (1, 0)])))]
  match CBOR.decodeEncoded (CBOR.encodeBytes v) with
  | .ok e =>
    (Strict.failures .deterministic S e false defaultFuel).map (fun f => (f.location, f.embeddedLabel?)) ==
      [("$[\"a-rather-long-key-that-shares-a-prefix-1\"]<cbor>",
        some "$[\"a-rather-long-key-that-shares-a-prefix-1\"]")]
  | .error _ => false

-- A key twice is invalid even where `any` matches the map (ADR 0011): the
-- command's verdict is `validate`'s.
#guard
  match schemaOfText "a = [any]" with
  | .ok S =>
    ((checkBytes S "81a201010102".toUTF8 { hex := true }).toJson "dup" "a" false).render ==
      "{\"file\":\"dup\",\"rule\":\"a\",\"result\":\"invalid\",\"failure\":{\"path\":\"$[0]\"," ++
      "\"reason\":\"the key 1 appears more than once: a map's keys must be distinct (RFC 8949 §5.6)\"}}"
  | .error _ => false

end CliTest

namespace CliTest

/-! ## Generating in a profile: sorting a map can change the verdict -/

#eval show IO Unit from do
  let .ok S := schemaOfText "m = { 1*1 tstr => any, \"x\" => uint }"
    | throw (IO.userError "no schema")
  let yx : CBOR := .map [("y", 2), ("x", 1)]
  -- Valid as it is, but not with its keys sorted.
  unless checkRoot S defaultFuel yx == some true do throw (IO.userError "yx")
  unless (writeIn (some .deterministic) S defaultFuel (some true) yx).isNone do
    throw (IO.userError "sorted yx should be dropped")
  unless (writeIn (some .preferred) S defaultFuel (some true) yx).map (hex ·.1) ==
      some "a2617902617801" do
    throw (IO.userError "preferred yx")

end CliTest

namespace CliTest

/-! ## Encoding variants -/

#eval show IO Unit from do
  let .ok S := schemaOfText "m = { 1*1 tstr => any, \"x\" => uint }"
    | throw (IO.userError "no schema")
  let r := Variants.variants S {} none 0 20
  -- Swapping entries makes the wildcard take "x": never kept.
  if r.cases.any (·.1.variant.change matches .swap _) then throw (IO.userError "swap kept")
  unless r.tally.verdict > 0 do throw (IO.userError "no swap dropped")
  -- Near misses of deterministic break one rule each.
  let r := Variants.variants S {} (some .deterministic) 0 20
  unless r.cases.size == 20 do throw (IO.userError s!"{r.cases.size} near misses")
  for c in r.cases do
    let some (_, v) := c.1.broken | throw (IO.userError "no rule broken")
    unless (CBOR.Profile.rulesOf .deterministic).any (fun (_, Q) => Q.firstViolation c.1.variant.encoded |>.isSome) do
      throw (IO.userError s!"{v}")

-- Variants of data given: each base is the data as written, if valid and,
-- with a profile, written in it; every variant is one change away from it.
#eval show IO Unit from do
  let .ok S := schemaOfText "m = { 1*1 tstr => any, \"x\" => uint }"
    | throw (IO.userError "no schema")
  let enc (hexText : String) : IO CBOR.Encoded := do
    let .ok b := cborBytes hexText.toUTF8 true | throw (IO.userError "hex")
    let .ok e := CBOR.decodeEncoded b | throw (IO.userError "decode")
    pure e
  let yx ← enc "a2617902617801"           -- {"y": 2, "x": 1}: valid, keys not sorted
  let xy ← enc "a2617801617902"           -- {"x": 1, "y": 2}: invalid (ADR 0004)
  let y ← enc "a1617902"                  -- {"y": 2}: invalid, "x" is missing
  let given (P? : Option CBOR.Profile) (e : CBOR.Encoded) : String :=
    match Variants.given (S := S) (fuel := defaultFuel) P? e 0 with
    | .ok _ => "ok" | .error .invalid => "invalid" | .error .unwritten => "unwritten"
    | .error .unknown => "unknown"
  unless [given none yx, given none xy, given none y, given (some .deterministic) yx] ==
      ["ok", "invalid", "invalid", "unwritten"] do
    throw (IO.userError "given")
  let .ok b := Variants.given (S := S) (fuel := defaultFuel) none yx 0 | throw (IO.userError "base")
  let .ok b2 := Variants.given (S := S) (fuel := defaultFuel) none yx 1 | throw (IO.userError "base")
  let r := Variants.ofBases none 20000 0 6 #[b, b2] { tally.values := 2 }
  unless r.cases.size == 6 do throw (IO.userError s!"{r.cases.size} variants")
  -- The bases take turns, and each variant is one change to the bytes given.
  unless r.cases.any (·.1.source == 0) && r.cases.any (·.1.source == 1) do
    throw (IO.userError "bases didn't take turns")
  for c in r.cases do
    unless yx.variants.any (·.encoded.serialize == c.1.variant.encoded.serialize) do throw (IO.userError "not a variant of the data given")

-- The rule a variant breaks, from one pass, is the one rule whose profile
-- it doesn't meet, even where a part's first violation hides another: keys
-- out of order and twice, or an indefinite-length string with a long chunk.
#guard
  let old (P : CBOR.Profile) (e : CBOR.Encoded) : Option (String × String) :=
    match P.rulesOf.filter fun (_, Q) => !CBOR.meets Q e with
    | [(n, Q)] => (Q.firstViolation e).map (n, toString ·)
    | _ => none
  let k (n : Nat) : CBOR.Encoded := .uint .imm n
  let str (w : CBOR.ArgWidth) : CBOR.Encoded := .text (.indefinite [⟨w, "a"⟩])
  let es : List CBOR.Encoded :=
    [.map (.definite .imm) [(k 2, .null), (k 1, .null), (k 1, .null)],
     .map (.definite .imm) [(k 2, .null), (k 1, .null)],
     .map (.definite .imm) [(k 1, .null), (k 1, .null)],
     .map .indefinite [(k 1, .null), (k 2, .null)],
     .array (.definite .imm) [str .imm, str .w1, .uint .w1 3],
     .array (.definite .imm) [str .imm], .array (.definite .imm) [str .w1], .float .double 0, k 1]
  [CBOR.Profile.deterministic, .preferred, .canonical7049, .wellFormed, { shortestArgs := true }].all fun P =>
    es.all fun e => (Variants.brokenRule P e).map (fun (n, v) => (n, toString v)) == old P e

/-! The version `cwtch --version` prints is the one in `lakefile.toml`, which the
flake reads too. -/
#eval show IO Unit from do
  let lake ← IO.FS.readFile "lakefile.toml"
  unless (lake.splitOn "\n").contains s!"version = \"{Cli.version}\"" do
    throw (IO.userError s!"Cli.version is {Cli.version}, but lakefile.toml says otherwise")
end CliTest
