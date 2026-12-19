import Cwytch

/-!
Writes the example CBOR files with cwytch's own encoder. From the
repository's root:

    lake env lean --run example/generate.lean
-/

open Cwytch

def bytesN (n : Nat) (b : UInt8 := 0) : CBOR := .bytes (List.replicate n b)

def date (s : String) : CBOR := .tag 0 (.text s)

/-! ## person.cddl -/

def personValid : CBOR := .map
  [ ("name", "Ada"), ("age", 36)
  , ("phones", .array [.array ["work", "555-0100"]])
  , ("nickname", "Countess") ]

def personBadAge : CBOR := .map [("name", "Ada"), ("age", 200)]

def personNoName : CBOR := .map [("age", 36), ("email", "ada@example.org")]

def personBadPhone : CBOR := .map
  [("name", "Ada"), ("age", 36), ("phones", .array [.array ["fax", "555-0199"]])]

/-! ## sensor.cddl -/

def sensorId : CBOR := .bytes [1, 2, 3, 4, 5, 6, 7, 8]

def reading (c : Int) (q : String) : CBOR := .array [CBOR.ofInt c, .text q]

def sensorValid : CBOR := .array
  [sensorId, date "2026-12-19T10:00:00Z", .array [reading 21 "good", reading (-3) "suspect"], 87]

def sensorTooHot : CBOR := .array
  [sensorId, date "2026-12-19T10:00:00Z", .array [reading 21 "good", reading 130 "good"]]

def sensorShortId : CBOR := .array
  [.bytes [1, 2, 3, 4, 5, 6, 7], date "2026-12-19T10:00:00Z", .array []]

def sensorUntaggedDate : CBOR := .array [sensorId, "2026-12-19T10:00:00Z", .array []]

/-! ## envelope.cddl -/

def payload (m : CBOR) : CBOR := .tag 24 (.bytes (CBOR.encode m))

def envelopeValid : CBOR := .array
  [payload (.map [(1, 7), (2, "hello")]), .array [bytesN 64 1]]

def envelopeTaggedSet : CBOR := .array
  [payload (.map [(1, 8), (2, "hello again")]), .tag 258 (.array [bytesN 64 1, bytesN 64 2])]

def envelopeBadMessage : CBOR := .array
  [payload (.map [(1, "seven"), (2, "hello")]), .array [bytesN 64 1]]

def envelopeShortSignature : CBOR := .array
  [payload (.map [(1, 7), (2, "hello")]), .array [bytesN 63 1]]

def envelopeNotCbor : CBOR := .array [.tag 24 (.bytes [0xff]), .array []]

def files : List (String × CBOR) :=
  [ ("person-valid", personValid), ("person-bad-age", personBadAge)
  , ("person-no-name", personNoName), ("person-bad-phone", personBadPhone)
  , ("sensor-valid", sensorValid), ("sensor-too-hot", sensorTooHot)
  , ("sensor-short-id", sensorShortId), ("sensor-untagged-date", sensorUntaggedDate)
  , ("envelope-valid", envelopeValid), ("envelope-tagged-set", envelopeTaggedSet)
  , ("envelope-bad-message", envelopeBadMessage)
  , ("envelope-short-signature", envelopeShortSignature)
  , ("envelope-not-cbor", envelopeNotCbor) ]

def main : IO Unit := do
  for (name, v) in files do
    IO.FS.writeBinFile s!"example/{name}.cbor" (CBOR.encodeBytes v)
  -- The same data in hex, for `--hex`.
  IO.FS.writeFile "example/person-valid.hex"
    (String.join ((CBOR.encode personValid).map CBOR.hexByte) ++ "\n")
  IO.println s!"wrote {files.length} CBOR files and person-valid.hex"
