import Cwtch.CBOR.Profile
import Cwtch.Derivation

/-!
# Strict decoding

Checking data against an encoding profile (ADR 0010) as well as a schema:
the encoding of the data, and of the CBOR that the schema says some of its
byte strings hold (`.cbor` and `.cborseq`), which one producer wrote with
the rest. Which byte strings those are comes from the validator's derivation
for valid data, so embedded content is checked only for valid data.
-/

namespace Cwtch.Strict

open CBOR Derivation

/-- A part whose encoding breaks a rule of the profile. -/
structure EncodingFailure where
  /-- The path of the byte string whose content (under `.cbor` or
  `.cborseq`) the part is in, if it is in one. Offsets are then from the
  start of that content. -/
  embedded : Option String := none
  violation : Violation
  /-- The part, in diagnostic notation with encoding indicators: worked out
  only when shown. -/
  part : Thunk (Option String)
  deriving Inhabited

/-- Where the part is: its path, through the byte string it is in. -/
def EncodingFailure.location (f : EncodingFailure) : String :=
  match f.embedded with
  | none => pathLabel f.violation.path
  | some p => p ++ "<cbor>" ++ ((pathLabel f.violation.path).drop 1).toString

/-- A violation in `e`, with the part it is about. -/
def failureOf (e : Encoded) (v : Violation) : EncodingFailure :=
  { violation := v, part := Thunk.mk fun _ => (e.at? v.path).map (·.toDiag) }

/-- Every part of `e` that breaks a rule of `P`, in order. -/
def topLevel (P : Profile) (e : Encoded) : List EncodingFailure :=
  (P.violations e).map (failureOf e)

/-- Every part of the content `b` of a byte string under `.cbor` (or
`.cborseq`, a sequence of items) that breaks a rule of `P`. -/
def contentFailures (P : Profile) (seq : Bool) (b : List UInt8) : List EncodingFailure :=
  if seq then
    -- Read as `decodeContent` does, in an indefinite-length array that isn't
    -- part of the content: its items start at offset 0.
    match decodeEncodedList (0x9f :: (b ++ [0xff])) with
    | .ok (e@(.array .indefinite xs)) => (collectList P [] 0 0 xs).1.map (failureOf e)
    | _ => []
  else
    match decodeEncodedList b with
    | .ok e => topLevel P e
    | .error _ => []

/-- Every part of the CBOR embedded in `v` that breaks a rule of `P`, byte
string by byte string, from the derivation `d` that `v` is valid. -/
def embeddedFailures {S : Schema} {v : CBOR} (P : Profile) (d : Matches S (.ref S.root []) v true) :
    List EncodingFailure :=
  (sites d).flatMap fun site =>
    match site.target with
    | .cbor seq =>
      match valueAt? v site.path with
      | some (.bytes b) => (contentFailures P seq b).map ({ · with embedded := some site.path.label })
      | _ => []
    | _ => []

/-- The parts of the data `e` that break a rule of `P`, then of the CBOR its
byte strings hold, which is checked only if `S` accepts the data:
all of them, or only the first (`all = false`), for which embedded CBOR is
looked at only if the data itself keeps the rules. -/
def failures (P : Profile) (S : Schema) (e : Encoded) (all : Bool) (fuel : Nat) :
    List EncodingFailure :=
  let top := topLevel P e
  if !all && !top.isEmpty then top.take 1
  else
    let fs := top ++ match h : checkRoot S fuel e.forget with
      | some true => embeddedFailures P (ofAccepted h)
      | _ => []
    if all then fs else fs.take 1

end Cwtch.Strict
