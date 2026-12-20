import Cwytch.CBOR

/-!
# The values of floats

A finite IEEE 754 float is `m * 2^e`, and a decimal in CDDL (`1.5e3`) is
`n * 10^k`: both are `s * 2^p * 5^q` for integers `s`, `p` and `q`, which is
`Num`. Comparing two `Num`s is integer arithmetic, so floats are compared
with each other, with integers and with CDDL literals exactly, without
rounding.

`FloatVal` adds the infinities and NaN. As in IEEE 754, `-0.0` equals
`0.0`, and NaN is not equal to anything, itself included.
-/

namespace Cwytch

/-- The number `s * 2^p * 5^q`. -/
structure Num where
  s : Int
  p : Int := 0
  q : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace Num

def ofInt (i : Int) : Num := { s := i }

/-- `n * 10^k`. -/
def ofDecimal (n k : Int) : Num := { s := n, p := k, q := k }

/-- The two numbers as integers with the same scale, to compare them. -/
def scaled (a b : Num) : Int × Int :=
  let p := min a.p b.p
  let q := min a.q b.q
  let up (x : Num) : Int := x.s * 2 ^ (x.p - p).toNat * 5 ^ (x.q - q).toNat
  (up a, up b)

def lt (a b : Num) : Bool := let (x, y) := scaled a b; decide (x < y)
def eq (a b : Num) : Bool := let (x, y) := scaled a b; x == y

end Num

/-- The value of a float. -/
inductive FloatVal where
  | num (n : Num)
  | inf (neg : Bool)
  | nan
  deriving Repr, Inhabited

/-- Bits of exponent and of fraction, and the exponent's bias. -/
def FloatWidth.layout : FloatWidth → Nat × Nat × Nat
  | .half => (5, 10, 15)
  | .single => (8, 23, 127)
  | .double => (11, 52, 1023)

/-- The value of an IEEE 754 bit pattern. -/
def FloatWidth.value (w : FloatWidth) (bits : Nat) : FloatVal :=
  let (e, f, bias) := w.layout
  let neg := bits / 2 ^ (e + f) % 2 == 1
  let exp := bits / 2 ^ f % 2 ^ e
  let frac := bits % 2 ^ f
  let sign (m : Nat) : Int := if neg then -(m : Int) else m
  if exp = 2 ^ e - 1 then (if frac = 0 then .inf neg else .nan)
  else if exp = 0 then .num { s := sign frac, p := 1 - (bias : Int) - f }
  else .num { s := sign (2 ^ f + frac), p := (exp : Int) - bias - f }

/-- How a value compares with a number: `none` when they are unordered (NaN). -/
def FloatVal.cmp (v : FloatVal) (n : Num) : Option Ordering :=
  match v with
  | .nan => none
  | .inf neg => some (if neg then .lt else .gt)
  | .num m => some (if m.eq n then .eq else if m.lt n then .lt else .gt)

/-- The numeric value of a data item, if it is a number. -/
def CBOR.numVal : CBOR → Option FloatVal
  | .uint n => some (.num (.ofInt n))
  | .nint n => some (.num (.ofInt (-1 - n)))
  | .float w bits => some (w.value bits)
  | _ => none

/-! ## Printing -/

/-- `s * 2^p` in decimal, exactly. -/
def Num.decimalBinary (s p : Int) : String :=
  let neg := s < 0
  let m := s.natAbs
  let body :=
    if 0 ≤ p then s!"{m * 2 ^ p.toNat}.0"
    else
      -- m / 2^k = m * 5^k / 10^k
      let k := (-p).toNat
      let digits := toString (m * 5 ^ k)
      let digits := "".pushn '0' (k + 1 - min digits.length (k + 1)) ++ digits
      let intPart := (digits.take (digits.length - k)).toString
      let frac := (digits.drop (digits.length - k)).toString
      let frac := String.ofList (frac.toList.reverse.dropWhile (· == '0')).reverse
      s!"{intPart}.{if frac.isEmpty then "0" else frac}"
  (if neg then "-" else "") ++ body

/-- A float in CBOR diagnostic notation (RFC 8949 §8): its value, and `_1`,
`_2` or `_3` for its width. -/
def CBOR.floatDiag (w : FloatWidth) (bits : Nat) : String :=
  let width := match w with | .half => "_1" | .single => "_2" | .double => "_3"
  let (e, f, _) := w.layout
  let value := match w.value bits with
    | .nan => "NaN"
    | .inf neg => if neg then "-Infinity" else "Infinity"
    | .num n =>
      -- `-0.0` keeps its sign, which `Num` doesn't.
      if n.s = 0 && bits / 2 ^ (e + f) % 2 == 1 then "-0.0"
      else Num.decimalBinary n.s n.p
  value ++ width

end Cwytch
