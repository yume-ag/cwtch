/-!
# Small helpers shared across modules

Kept free of imports, so the parser, the CBOR codec and the regular
expressions can all use them.
-/

/-- The value of a hex digit, in either case. -/
def Char.hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The value of a byte that is an ASCII hex digit. -/
def UInt8.hexVal? (c : UInt8) : Option Nat := (Char.ofNat c.toNat).hexVal?

/-- A `bind` in `Except` succeeds when both steps do. -/
theorem Except.bind_eq_ok {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
