import Cwytch

/-!
# Helpers shared by the test modules
-/

open Cwytch

namespace CwytchTest

/-- Whether `s` parses as a CDDL file. -/
def parses (s : String) : Bool := (Parse.parseFile s).isOk

/-- Parse and format, or the parse error. -/
def fmt (s : String) : String :=
  match Parse.parseFile s with
  | .ok f => Format.file f
  | .error e => s!"error: {e}"

/-- The problems the resolver finds in `s`, or the parse error. -/
def problems (s : String) : List String :=
  match Parse.parseFile s with
  | .ok f => (Resolve.resolve f.rules).problems.toList.map toString
  | .error e => [s!"parse error: {e}"]

/-- A byte string of `n` bytes `b`. -/
def bytesN (n : Nat) (b : UInt8 := 0) : CBOR := .bytes (List.replicate n b)

/-- Check `v` against the rule `rule` of `S` rather than its root. -/
def validateAt (S : Schema) (rule : String) (v : CBOR) : Bool :=
  validate { S with root := rule } v

/-- The first failure `explain` finds for `v` against `S`, as `path: reason`. -/
def firstFailure (S : Schema) (v : CBOR) : String :=
  match explain S v with
  | none => "valid"
  | some a => match a.firstFailure with
    | some (p, m) => s!"{p}: {m}"
    | none => "no failure found"

end CwytchTest
