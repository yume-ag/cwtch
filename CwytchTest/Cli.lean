import CwytchTest.Util

/-!
# The command line: options, JSON output, checking many inputs

Lake runs this from the repository's root, so the files under `example/` can
be read.
-/

open Cwytch Cwytch.Cli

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

/-! ## Generating -/

#guard hex [0x00, 0x0f, 0xa5, 0xff] == "000fa5ff"
#guard fileNumber 7 == "00007" && fileNumber 123456 == "123456"
#guard (match parseOpts ["--invalid", "--coverage"] {} with
  | .ok o => o.invalid && o.coverage
  | .error _ => false)
#guard columns [["a", "bb", "c"], ["ccc", "d", ""]] == ["a    bb  c", "ccc  d"]

/-! ## Checking inputs, as JSON Lines -/

def line (S : Schema) (hex : Bool) (file : String) (fuel := defaultFuel) : IO String := do
  return ((← checkInput S hex false s!"example/{file}" fuel).toJson file "person" false).render

#eval show IO Unit from do
  let .ok S := schemaOfText (← IO.FS.readFile "example/person.cddl")
    | throw (IO.userError "person.cddl doesn't give a schema")
  let expect (got want : String) : IO Unit :=
    unless got == want do throw (IO.userError s!"got {got}\nwanted {want}")
  expect (← line S false "person-valid.cbor")
    "{\"file\":\"person-valid.cbor\",\"rule\":\"person\",\"result\":\"valid\"}"
  expect (← line S true "person-valid.hex")
    "{\"file\":\"person-valid.hex\",\"rule\":\"person\",\"result\":\"valid\"}"
  expect (← line S false "person-bad-age.cbor")
    ("{\"file\":\"person-bad-age.cbor\",\"rule\":\"person\",\"result\":\"invalid\"," ++
      "\"failure\":{\"path\":\"$[\\\"age\\\"]\",\"reason\":\"expected 0..150\"}}")
  -- No verdict: the input isn't hex, or isn't there.
  expect (← line S true "person.cddl")
    "{\"file\":\"person.cddl\",\"rule\":\"person\",\"result\":\"error\",\"error\":\"it is not hex\"}"
  -- No verdict: the validator ran out of fuel, which is not a rejection.
  expect (← line S false "person-valid.cbor" (fuel := 1))
    ("{\"file\":\"person-valid.cbor\",\"rule\":\"person\",\"result\":\"unknown\"," ++
      s!"\"error\":\"{outOfFuelMsg}\"" ++ "}")
  let missing ← line S false "no-such-file.cbor"
  unless (missing.splitOn "\"result\":\"error\",\"error\":\"can't read it: ").length == 2 do
    throw (IO.userError s!"unexpected: {missing}")

end CliTest
