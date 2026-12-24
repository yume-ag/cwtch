import Cwtch.Load
import Cwtch.Validator
import Cwtch.CBOR.Decode
import Cwtch.Explain
import Cwtch.Json
import Cwtch.Strict

/-!
# Checking one input

What `cwtch validate` does with the bytes of one input, without reading
them: decode, validate, check how they are written (`--encoding`), and
explain; then the outcome as text or as a line of JSON Lines.
-/

namespace Cwtch

/-- How to check an input. -/
structure CheckOpts where
  /-- The input is written in hex. -/
  hex : Bool := false
  /-- Keep the whole tree; otherwise an invalid one is pruned to its failures,
  and a valid one has none. -/
  full : Bool := false
  fuel : Nat := defaultFuel
  /-- Also check how the data is written, against this profile. -/
  profile : Option CBOR.Profile := none
  /-- With `profile`, every part that breaks a rule, not only the first. -/
  allViolations : Bool := false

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
    -- With `allViolations`: every part that breaks a rule, `f` first.
    (all : List Strict.EncodingFailure)
  /-- The validator ran out of fuel, so there is no verdict: more fuel may give one. -/
  | unknown
  /-- It couldn't be read as CBOR, so there is no verdict. -/
  | error (msg : String)

/-- Check the input `raw` against `schema`. -/
def checkBytes (schema : Schema) (raw : ByteArray) (o : CheckOpts := {}) : Outcome := Id.run do
  let bytes ← match cborBytes raw o.hex with
    | .ok b => pure b
    | .error e => return .error e
  match CBOR.decodeEncoded bytes with
  | .error e => return .error s!"it is not CBOR the validator can read: {e}"
  | .ok enc =>
    let v := enc.forget
    let verdict := checkRoot schema o.fuel v
    -- The encoding of the data, then of the CBOR its byte strings hold.
    let bad := match o.profile with
      | some P => Strict.failuresOf P schema enc o.allViolations fun _ => ⟨verdict, rfl⟩
      | none => []
    if let f :: _ := bad then
      let failure := if verdict == some false then (annotate schema v o.fuel).firstFailure else none
      return .encoding (o.profile.map (·.describe) |>.getD "") f verdict failure
        (if o.allViolations then bad else [])
    match verdict with
    | some true => return .valid (if o.full then some (annotate schema v o.fuel) else none)
    | some false =>
      let a := annotate schema v o.fuel
      return .invalid a.firstFailure (if o.full then a else a.prune)
    | none => return .unknown

/-- The exit status `cwtch validate` gives for the outcome: 0 if valid, 1 if
not (or not written as asked), 2 for no verdict. -/
def Outcome.exitCode : Outcome → UInt32
  | .valid _ => 0
  | .invalid .. | .encoding .. => 1
  | _ => 2

/-- Whether the outcome is no verdict, which is reported on standard error. -/
def Outcome.isError : Outcome → Bool
  | .unknown | .error _ => true
  | _ => false

/-! ## As JSON -/

/-- A line of JSON Lines about one value: what it is (`file` or `index`),
the rule, the result, then `fields`, without those that are `none`. -/
def Json.line (what : String × Json) (root result : String) (fields : List (String × Option Json) := []) :
    Json :=
  Json.objOpt ([(what.1, some what.2), ("rule", some (.str root)), ("result", some (.str result))] ++ fields)

/-- Where a value fails and why, as JSON, then `more`. -/
def failureJson (failure : String × String) (more : List (String × Json) := []) : Json :=
  .obj ([("path", .str failure.1), ("reason", .str failure.2)] ++ more)

/-- A part that breaks a rule of a profile, as JSON: the rule (by default its
name), the part's path, the byte string it is in if any, its offset and the
detail, then `more`. -/
def CBOR.Violation.toJson (v : CBOR.Violation) (path : String) (embedded : Option String := none)
    (rule := v.rule.name) (more : List (String × Option Json) := []) : Json :=
  Json.objOpt ([("rule", some (.str rule)), ("path", some (.str path)), ("embedded", embedded.map .str),
    ("offset", some (.num v.offset)), ("detail", some (.str v.detail))] ++ more)

/-- An encoding failure as JSON, with the part if `part`. -/
def Strict.EncodingFailure.toJson (f : Strict.EncodingFailure) (part : Bool) : Json :=
  f.violation.toJson f.location f.embeddedLabel?
    (more := [("part", if part then f.part.get.map .str else none)])

/-- One input's outcome as a line of JSON Lines, with its tree if `full`. -/
def Outcome.toJson (path root : String) (full : Bool) : Outcome → Json
  | .valid tree => Json.line ("file", .str path) root "valid" [("tree", tree.map Annot.toJson)]
  | .invalid failure tree =>
    Json.line ("file", .str path) root "invalid"
      [("failure", failure.map (failureJson ·)), ("tree", if full then some tree.toJson else none)]
  | .encoding profile f schema failure all =>
    Json.line ("file", .str path) root "encoding"
      [("profile", some (.str profile)),
       ("encoding", some (f.toJson true)),
       ("violations", if all.isEmpty then none else some (.arr (all.map (·.toJson false)))),
       ("schema", some (.str (match schema with
         | some true => "valid" | some false => "invalid" | none => "unknown"))),
       ("failure", failure.map (failureJson ·))]
  | .unknown => Json.line ("file", .str path) root "unknown" [("error", some (.str outOfFuelMsg))]
  | .error msg => Json.line ("file", .str path) root "error" [("error", some (.str msg))]

/-- One input's outcome as text, the lines without a final newline: for
standard error if `isError`, otherwise for standard output. -/
def Outcome.toText (path root : String) : Outcome → String
  | .valid tree =>
    s!"valid: {path} matches {root}" ++ (match tree with | some t => "\n" ++ t.render | none => "")
  | .invalid failure tree =>
    let first := match failure with
      | some (p, m) => s!"\n  at {p}: {m}"
      | none => ""
    s!"invalid: {path} does not match {root}{first}\n\n{tree.render}"
  | .encoding profile f schema failure all =>
    let v := f.violation
    let place := match f.embeddedLabel? with
      | some p => s!"in the CBOR in the byte string at {p}, byte {v.offset} of it"
      | none => s!"byte {v.offset}"
    let head := s!"encoding: {path} isn't written as {profile} requires\n  {place}, at {f.location}: {v.detail} ({v.rule.name})"
    let part := match f.part.get with
      | some part => [s!"  the part: {shorten part 70}"]
      | none => []
    let more := if all.length > 1 then
        s!"  and {all.length - 1} more:" :: (all.drop 1).map fun g =>
          let w := g.violation
          let place := match g.embedded with
            | some _ => s!"in embedded CBOR, byte {w.offset}"
            | none => s!"byte {w.offset}"
          s!"    {place}, at {g.location}: {w.detail} ({w.rule.name})"
      else []
    let verdict := match schema, failure with
      | some true, _ => s!"  apart from that, it matches {root}"
      | some false, some (p, m) => s!"  it doesn't match {root} either: at {p}: {m}"
      | some false, none => s!"  it doesn't match {root} either"
      | none, _ => s!"  no verdict on whether it matches {root}: {outOfFuelMsg}"
    "\n".intercalate (head :: part ++ more ++ [verdict])
  | .unknown => s!"cwtch: {path}: no verdict: {outOfFuelMsg} (try more --fuel)"
  | .error msg => s!"cwtch: {path}: {msg}"

end Cwtch
