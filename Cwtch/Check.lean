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
  let some bytes := cborBytes raw o.hex | return .error "it is not hex"
  match CBOR.decodeEncoded bytes with
  | .error e => return .error s!"it is not CBOR the validator can read: {e}"
  | .ok enc =>
    let v := enc.forget
    let verdict := checkRoot schema o.fuel v
    -- The encoding of the data, then of the CBOR its byte strings hold.
    let bad := match o.profile with
      | some P => Strict.failures P schema enc o.allViolations o.fuel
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
        ("path", some (.str f.location)), ("embedded", f.embeddedLabel?.map .str),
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
