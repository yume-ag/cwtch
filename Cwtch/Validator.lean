import Cwtch.Validator.Memo

/-!
# Validating data

`checkRoot` and `validate`, the entry points. They are defined here, after
`Cwtch.Validator.Memo`, so that their compiled code, and that of every module
importing this one, runs the remembering checker that `@[csimp]` swaps in for
`checkTy` (ADR 0003, ADR 0012).
-/

namespace Cwtch

/-- Fuel used by `validate`: 2^20. Each nested check costs one, so fuel bounds
how deep checks nest, not how many there are. Cardano's `plutus_data` nested as
deep as the decoder allows, through its 129-way `constr` choice, needs about
67,000. A schema that refers to itself without consuming data runs out in a
few tens of milliseconds; fuel is monotone, so more never changes a verdict.
The total work is not bounded by fuel: ordered choices can repeat checks
(ADR 0012). -/
def defaultFuel : Nat := 2 ^ 20

/-- The outcome for `v` as a whole, within `fuel`: `false` if a map in it has
a key twice (ADR 0011), otherwise whether it matches the root of `S`. -/
def checkRoot (S : Schema) (fuel : Nat) (v : CBOR) : Option Bool :=
  if v.distinct then checkTy S fuel (.ref S.root []) v else some false

/-- Whether `v` is valid for `S`, within `fuel`. -/
def validate (S : Schema) (v : CBOR) (fuel := defaultFuel) : Bool :=
  checkRoot S fuel v == some true

end Cwtch
