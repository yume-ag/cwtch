import Cwtch

/-!
# The examples in `example/`

Each data file gets the verdict `example/README.md` gives it, read and
validated as `cwtch validate` does. Lake runs this from the repository's
root.
-/

open Cwtch

namespace ExamplesTest

/-- Validate `example/data` against the first rule of `example/spec`. -/
def verdict (spec data : String) (hex := false) : IO Bool := do
  let src ← IO.FS.readFile s!"example/{spec}"
  let S ← IO.ofExcept ((schemaOfText src spec).mapError (s!"{spec}: " ++ ·))
  match checkBytes S (← IO.FS.readBinFile s!"example/{data}") { hex } with
  | .valid _ => return true
  | .invalid .. => return false
  | .unknown => throw (IO.userError s!"{data}: {outOfFuelMsg}")
  | .error e => throw (IO.userError s!"{data}: {e}")
  | .encoding .. => throw (IO.userError s!"{data}: no profile was asked for")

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
  , ("envelope.cddl", "envelope-not-cbor.cbor", false)
  , ("envelope.cddl", "envelope-unsorted.cbor", true) ]

#eval show IO Unit from do
  for (spec, data, want) in cases do
    let got ← verdict spec data
    unless got == want do
      throw (IO.userError s!"{data}: expected {if want then "valid" else "invalid"}")
  unless ← verdict "person.cddl" "person-valid.hex" (hex := true) do
    throw (IO.userError "person-valid.hex: expected valid")
  unless ← verdict "person.cddl" "person-indefinite.hex" (hex := true) do
    throw (IO.userError "person-indefinite.hex: expected valid")

-- The messy file parses, and formats the same way twice.
#eval show IO Unit from do
  let src ← IO.FS.readFile "example/format-me.cddl"
  let .ok f := Parse.parseFile src | throw (IO.userError "format-me.cddl doesn't parse")
  let once := Format.file f
  let .ok f' := Parse.parseFile once | throw (IO.userError "formatted file doesn't parse")
  unless Format.file f' == once do throw (IO.userError "formatting is not stable")

end ExamplesTest
