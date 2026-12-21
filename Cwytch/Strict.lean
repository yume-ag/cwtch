import Cwytch.CBOR.Profile
import Cwytch.NearMiss

/-!
# Strict decoding

Checking data against an encoding profile (ADR 0010) as well as a schema:
the encoding of the data, and of the CBOR that the schema says some of its
byte strings hold (`.cbor` and `.cborseq`), which one producer wrote with
the rest. Which byte strings those are comes from the validator's derivation
for valid data, so embedded content is checked only for valid data.
-/

namespace Cwytch.Strict

open CBOR

/-- A part whose encoding breaks a rule of the profile. -/
structure EncodingFailure where
  /-- The path of the byte string whose content (under `.cbor` or
  `.cborseq`) the part is in, if it is in one. Offsets are then from the
  start of that content. -/
  embedded : Option String := none
  violation : Violation
  /-- The part, in diagnostic notation with encoding indicators. -/
  part : Option String
  deriving Inhabited

/-- Where the part is: its path, through the byte string it is in. -/
def EncodingFailure.location (f : EncodingFailure) : String :=
  match f.embedded with
  | none => pathLabel f.violation.path
  | some p => p ++ "<cbor>" ++ ((pathLabel f.violation.path).drop 1).toString

/-- A violation in `e`, with the part it is about. -/
def failureOf (e : Encoded) (v : Violation) : EncodingFailure :=
  { violation := v, part := (e.at? v.path).map (·.toDiag) }

/-- The first part of `e` that breaks a rule of `P`. -/
def topLevel (P : Profile) (e : Encoded) : Option EncodingFailure :=
  (P.firstViolation e).map (failureOf e)

/-- The first part of the content `b` of a byte string under `.cbor` (or
`.cborseq`, a sequence of items) that breaks a rule of `P`. -/
def contentFailure (P : Profile) (seq : Bool) (b : List UInt8) : Option EncodingFailure :=
  if seq then
    -- Read as `decodeContent` does, in an indefinite-length array that isn't
    -- part of the content: its items start at offset 0.
    match decodeEncodedList (0x9f :: (b ++ [0xff])) with
    | .ok (e@(.array .indefinite xs)) =>
      match checkList P [] 0 0 xs with
      | .error v => some (failureOf e v)
      | .ok _ => none
    | _ => none
  else
    match decodeEncodedList b with
    | .ok e => topLevel P e
    | .error _ => none

/-- The first part of CBOR embedded in `v` (which matches `S`) that breaks a
rule of `P`. -/
def embeddedFailure (P : Profile) (S : Schema) (v : CBOR) (fuel : Nat) : Option EncodingFailure :=
  (NearMiss.sites S v fuel).findSome? fun site =>
    match site.target with
    | .cbor seq =>
      match NearMiss.valueAt? v site.path with
      | some (.bytes b) => (contentFailure P seq b).map ({ · with embedded := some site.path.label })
      | _ => none
    | _ => none

end Cwytch.Strict
