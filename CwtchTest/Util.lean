import Cwtch

/-!
# Helpers shared by the test modules
-/

open Cwtch

namespace CwtchTest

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

/-- The first failure `explain` finds for `v` against `S` with `fuel`, as
`path: reason`. -/
def firstFailure (S : Schema) (v : CBOR) (fuel := defaultFuel) : String :=
  match explain S v fuel with
  | none => "valid"
  | some a => match a.firstFailure with
    | some (p, m) => s!"{p}: {m}"
    | none => "no failure found"


/-- The schema in `src`, rooted at `rule`, or an empty one if it doesn't
load. Tests write `schema`, which checks that it loads. -/
def schemaOrEmpty (src rule : String) : Schema :=
  match schemaOfText src (root := some rule) with
  | .ok S => S
  | .error _ => { rules := [], root := rule }

open Lean Elab Term in
/-- `schema "src" "rule"`: the schema in `src`, rooted at `rule`. Whether it
loads is checked when the test compiles, and a schema that doesn't is an
error there: an empty schema in its place would let a test pass without
checking anything. -/
elab "schema " src:str ppSpace rule:str : term => do
  match schemaOfText src.getString (root := some rule.getString) with
  | .ok _ => elabTerm (← `(schemaOrEmpty $src $rule)) (some (mkConst ``Schema))
  | .error e => throwErrorAt src "this schema doesn't load: {e}"

/-- The bytes that the hex digits `s` spell (none if they don't). -/
def bytesOf (s : String) : ByteArray := ⟨((Parse.decodeHex s).getD []).toArray⟩

/-- Bytes in hex, lower case. -/
abbrev hexOf : List UInt8 → String := Cli.hex

/-- Fail, showing both, unless `got` is `want`. -/
def expect (got want : String) : IO Unit :=
  unless got == want do throw (IO.userError s!"got {got}\nwanted {want}")


open Lean Elab Command in
/-- `#check_axioms c₁ c₂ …`: an error unless each theorem depends on no axioms
but Lean's standard three. A `sorry` only warns, and `native_decide` adds an
axiom that trusts the compiler: either makes this fail. -/
elab "#check_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| collectAxioms n
    let extra := axs.filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      logErrorAt id m!"{n} depends on {extra.toList}"

end CwtchTest
