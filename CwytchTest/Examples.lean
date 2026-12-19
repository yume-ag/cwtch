import Cwytch

/-!
# The examples in `example/`

Each data file gets the verdict `example/README.md` gives it, read and
validated as `cwytch validate` does. Lake runs this from the repository's
root.
-/

open Cwytch

namespace ExamplesTest

/-- Validate `example/data` against the first rule of `example/spec`. -/
def verdict (spec data : String) (hex := false) : IO Bool := do
  let src ← IO.FS.readFile s!"example/{spec}"
  let f ← match Parse.parseFile src spec with
    | .ok f => pure f
    | .error e => throw (IO.userError s!"{e}")
  let r := Resolve.resolve f.rules
  let S ← match r.schema (r.firstRule?.getD "") with
    | .ok S => pure S
    | .error ds => throw (IO.userError s!"{spec}: {ds.toList.map toString}")
  let raw ← IO.FS.readBinFile s!"example/{data}"
  let bytes ← if hex then
      match (String.fromUTF8? raw).bind Resolve.decodeHex with
      | some b => pure (ByteArray.mk b.toArray)
      | none => throw (IO.userError s!"{data} is not hex")
    else pure raw
  match CBOR.decode bytes with
  | .ok v => return validate S v
  | .error e => throw (IO.userError s!"{data}: {e}")

def cases : List (String × String × Bool) :=
  [ ("person.cddl", "person-valid.cbor", true)
  , ("person.cddl", "person-bad-age.cbor", false)
  , ("person.cddl", "person-no-name.cbor", false)
  , ("person.cddl", "person-bad-phone.cbor", false)
  , ("sensor.cddl", "sensor-valid.cbor", true)
  , ("sensor.cddl", "sensor-too-hot.cbor", false)
  , ("sensor.cddl", "sensor-short-id.cbor", false)
  , ("sensor.cddl", "sensor-untagged-date.cbor", false)
  , ("envelope.cddl", "envelope-valid.cbor", true)
  , ("envelope.cddl", "envelope-tagged-set.cbor", true)
  , ("envelope.cddl", "envelope-bad-message.cbor", false)
  , ("envelope.cddl", "envelope-short-signature.cbor", false)
  , ("envelope.cddl", "envelope-not-cbor.cbor", false) ]

#eval show IO Unit from do
  for (spec, data, want) in cases do
    let got ← verdict spec data
    unless got == want do
      throw (IO.userError s!"{data}: expected {if want then "valid" else "invalid"}")
  unless ← verdict "person.cddl" "person-valid.hex" (hex := true) do
    throw (IO.userError "person-valid.hex: expected valid")

-- The messy file parses, and formats the same way twice.
#eval show IO Unit from do
  let src ← IO.FS.readFile "example/format-me.cddl"
  let .ok f := Parse.parseFile src | throw (IO.userError "format-me.cddl doesn't parse")
  let once := Format.file f
  let .ok f' := Parse.parseFile once | throw (IO.userError "formatted file doesn't parse")
  unless Format.file f' == once do throw (IO.userError "formatting is not stable")

end ExamplesTest
