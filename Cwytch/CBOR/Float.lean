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

end Cwytch

namespace Cwytch

/-- A number as CDDL writes it, exactly: a decimal (`-1.5e3`) or a hex float
(`0x1.8p3`). -/
def Num.parse (src : String) : Option Num := do
  let (neg, cs) := match src.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let sign (m : Nat) : Int := if neg then -(m : Int) else m
  let digitsOf (base : Nat) (ds : List Char) : Option Nat :=
    ds.foldlM (fun acc c => do
      let d ← if c.isDigit then some (c.toNat - '0'.toNat)
        else if base == 16 && 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
        else none
      return acc * base + d) 0
  let expOf (ds : List Char) : Option Int := match ds with
    | '-' :: ds => do return -((← digitsOf 10 ds) : Int)
    | '+' :: ds => do return ((← digitsOf 10 ds) : Int)
    | ds => do return ((← digitsOf 10 ds) : Int)
  match cs with
  | '0' :: x :: rest =>
    if x == 'x' || x == 'X' then
      -- A hex float: mantissa digits, an optional fraction, and a binary exponent.
      let (mant, expPart) := rest.span (fun c => c != 'p' && c != 'P')
      let (intPart, fracPart) := mant.span (· != '.')
      let frac := fracPart.drop 1
      let m ← digitsOf 16 (intPart ++ frac)
      let e ← match expPart with
        | _ :: ds => expOf ds
        | [] => some 0
      return { s := sign m, p := e - 4 * frac.length }
    else decimal cs sign digitsOf expOf
  | _ => decimal cs sign digitsOf expOf
where
  decimal (cs : List Char) (sign : Nat → Int) (digitsOf : Nat → List Char → Option Nat)
      (expOf : List Char → Option Int) : Option Num := do
    let (mant, expPart) := cs.span (fun c => c != 'e' && c != 'E')
    let (intPart, fracPart) := mant.span (· != '.')
    let frac := fracPart.drop 1
    if intPart.isEmpty then none
    let n ← digitsOf 10 (intPart ++ frac)
    let e ← match expPart with
      | _ :: ds => expOf ds
      | [] => some 0
    return Num.ofDecimal (sign n) (e - frac.length)

/-- A number in decimal, exactly. -/
def Num.toDecimal (n : Num) : String :=
  -- s * 2^p * 5^q = N / 10^k, with k large enough for N to be whole.
  let k := (max 0 (max (-n.p) (-n.q))).toNat
  let whole := n.s.natAbs * 2 ^ (n.p + k).toNat * 5 ^ (n.q + k).toNat
  let digits := toString whole
  let digits := "".pushn '0' (k + 1 - min digits.length (k + 1)) ++ digits
  let intPart := (digits.take (digits.length - k)).toString
  let frac := String.ofList ((digits.drop (digits.length - k)).toString.toList.reverse.dropWhile (· == '0')).reverse
  (if n.s < 0 then "-" else "") ++ (if frac.isEmpty then intPart else s!"{intPart}.{frac}")


/-! ## Rounding to a float -/

/-- The number of bits of `n` (0 for 0). `fuel` bounds the steps; `n + 1` is
plenty, as each step halves `n`. Structural, so the kernel can evaluate it. -/
def Nat.bitLen : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else Nat.bitLen fuel (n / 2) + 1

/-- The float of width `w` nearest to `x` (ties to even), as an encoder would
write `x`. A CDDL decimal literal stands for its nearest double (ADR 0005). Too
large a value rounds to an infinity. -/
def Num.roundTo (w : FloatWidth) (x : Num) : FloatVal :=
  let (_, f, bias) := w.layout
  if x.s = 0 then .num { s := 0 } else
  let neg := x.s < 0
  -- x = a / b, with a and b positive.
  let a : Nat := x.s.natAbs * 2 ^ x.p.toNat * 5 ^ x.q.toNat
  let b : Nat := 2 ^ (-x.p).toNat * 5 ^ (-x.q).toNat
  -- e = ⌊log₂ (a / b)⌋: from the bit lengths, less one if that overshoots.
  let e0 : Int := (Nat.bitLen (a + 1) a : Int) - Nat.bitLen (b + 1) b
  let atLeast (e : Int) : Bool :=
    if 0 ≤ e then b * 2 ^ e.toNat ≤ a else b ≤ a * 2 ^ (-e).toNat
  let e := if atLeast e0 then e0 else e0 - 1
  -- The unit in the last place: normal numbers keep `f` bits after the
  -- leading one; subnormal ones share the smallest exponent.
  let t := max e (1 - (bias : Int)) - f
  let (num, den) := if 0 ≤ t then (a, b * 2 ^ t.toNat) else (a * 2 ^ (-t).toNat, b)
  let q := num / den
  let r := num % den
  let m := if 2 * r > den || (2 * r == den && q % 2 == 1) then q + 1 else q
  -- Too large for the width: m * 2^t ≥ 2^(bias + 1).
  let overflow := if t ≤ (bias : Int) + 1 then m ≥ 2 ^ ((bias : Int) + 1 - t).toNat else m > 0
  if overflow then .inf neg
  else .num { s := if neg then -(m : Int) else m, p := t }

/-- How two values compare: `none` if either is NaN. -/
def FloatVal.compare : FloatVal → FloatVal → Option Ordering
  | .nan, _ | _, .nan => none
  | .inf a, .inf b => some (if a == b then .eq else if a then .lt else .gt)
  | .inf a, .num _ => some (if a then .lt else .gt)
  | .num _, .inf b => some (if b then .gt else .lt)
  | .num m, .num n => some (if m.eq n then .eq else if m.lt n then .lt else .gt)

/-- The bit pattern of the double whose value is `n`, which must be one (as
`roundTo .double` gives): the inverse of `FloatWidth.value .double`. -/
def Num.toDoubleBits (n : Num) : Nat :=
  if n.s = 0 then 0 else
  let sign := if n.s < 0 then 2 ^ 63 else 0
  let m := n.s.natAbs * 2 ^ n.q.toNat * 5 ^ n.q.toNat
  -- n = m * 2^p, with m shifted to 53 bits: 2^52 ≤ m' < 2^53.
  let len := Nat.bitLen (m + 1) m
  let shift : Int := 53 - (len : Int)
  let m' := if 0 ≤ shift then m * 2 ^ shift.toNat else m / 2 ^ (-shift).toNat
  let e := n.p - shift
  let biased := e + 52 + 1023
  if 1 ≤ biased then sign + biased.toNat * 2 ^ 52 + (m' - 2 ^ 52)
  -- Subnormal: m * 2^p = k * 2^-1074.
  else sign + m * 2 ^ (n.p + 1074).toNat

/-- Whether a value is one a float of width `w` can hold exactly: what
`#7.25`, `#7.26` and `#7.27` (`float16`, `float32`, `float64`) mean, whatever
width the value was encoded with (RFC 8610 §2.2.3). Infinities and NaN fit
every width. -/
def FloatVal.fits (w : FloatWidth) : FloatVal → Bool
  | .num m => (m.roundTo w).compare (.num m) == some .eq
  | _ => true

/-! ## Printing -/

/-- `m * 10^e` as a float literal: with `.0` if it is whole, and with an
exponent if it is very large or very small, as in RFC 8949's diagnostic
notation (`65504.0`, `0.00006103515625`, `1.0e+300`, `5.960464477539063e-8`). -/
def Num.floatText (neg : Bool) (m : Nat) (e : Int) : String :=
  let ds := toString m
  -- The number of digits before the decimal point.
  let point : Int := ds.length + e
  let body :=
    if 0 < point && point ≤ 21 then
      let p := point.toNat
      if p ≥ ds.length then ds ++ "".pushn '0' (p - ds.length) ++ ".0"
      else (ds.take p).toString ++ "." ++ (ds.drop p).toString
    else if -6 < point && point ≤ 0 then
      "0." ++ "".pushn '0' (-point).toNat ++ ds
    else
      let rest := (ds.drop 1).toString
      let ex := point - 1
      s!"{(ds.take 1).toString}.{if rest.isEmpty then "0" else rest}e{if ex < 0 then "-" else "+"}{ex.natAbs}"
  (if neg then "-" else "") ++ body

/-- `m * 10^e` without the trailing zeros of `m`. `fuel` bounds the steps. -/
def Num.dropZeros : Nat → Nat → Int → Nat × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e => if m ≠ 0 && m % 10 == 0 then Num.dropZeros fuel (m / 10) (e + 1) else (m, e)

/-- The shortest decimal that rounds back to `n` at width `w`, where `n` is a
value a float of that width holds: `1.1` for the double nearest 1.1, rather
than its exact value `1.100000000000000088817841970012523233890533447265625`. -/
def Num.shortest (w : FloatWidth) (n : Num) : String :=
  let neg := n.s < 0
  -- |n| = whole / 10^k.
  let k := (max 0 (max (-n.p) (-n.q))).toNat
  let whole := n.s.natAbs * 2 ^ (n.p + k).toNat * 5 ^ (n.q + k).toNat
  let len := (toString whole).length
  -- `whole` rounded to `d` significant digits, if that rounds back to `n`.
  let attempt (d : Nat) : Option (Nat × Int) :=
    let cut := len - d
    let m := (whole + 5 * 10 ^ cut / 10) / 10 ^ cut
    let e : Int := (cut : Int) - k
    let cand := Num.ofDecimal (if neg then -(m : Int) else m) e
    if (cand.roundTo w).compare (.num n) == some .eq then some (m, e) else none
  if whole = 0 then (if neg then "-0.0" else "0.0") else
  let (m, e) := ((List.range len).findSome? (attempt <| · + 1)).getD (whole, -(k : Int))
  let (m, e) := Num.dropZeros (toString m).length m e
  Num.floatText neg m e

/-- A float in CBOR diagnostic notation (RFC 8949 §8): its value, as the shortest
decimal that rounds back to it as a double (as RFC 8949 Appendix A writes
them), and `_1`, `_2` or `_3` for its width. A single-precision 1.1 is
`1.100000023841858_2`, not `1.1_2`. -/
def CBOR.floatDiag (w : FloatWidth) (bits : Nat) : String :=
  let width := match w with | .half => "_1" | .single => "_2" | .double => "_3"
  let (e, f, _) := w.layout
  let value := match w.value bits with
    | .nan => "NaN"
    | .inf neg => if neg then "-Infinity" else "Infinity"
    | .num n =>
      -- `-0.0` keeps its sign, which `Num` doesn't.
      if n.s = 0 && bits / 2 ^ (e + f) % 2 == 1 then "-0.0"
      else Num.shortest .double n
  value ++ width

/-- The value of a number. -/
def CBOR.numValue? : CBOR → Option FloatVal
  | .uint n => some (.num (.ofInt n))
  | .nint n => some (.num (.ofInt (-1 - n)))
  | .float w bits => some (w.value bits)
  | _ => none

end Cwytch
