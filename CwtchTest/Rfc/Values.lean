import CwtchTest.Rfc.Util

/-!
# Values and ranges

Literal values (§2.2.1) and ranges (§2.2.2.1). Integers and floats are
different kinds of number: `1` includes no float and `1.5` no integer, and a
range is between integers or between floats.
-/

open Cwtch Rfc

namespace Rfc.Values

/-! ## Ranges (RFC 8610 §2.2.2.1)

`..` includes both bounds; `...` excludes the upper bound. -/

-- The upper bound of an inclusive range matches.
#guard check "a = 1 .. 3" 3 matches .ok true

-- "If the lower bound exceeds the upper bound, the resulting type is the
-- empty set": its lower value doesn't match.
#guard check "a = 3 .. 1" 3 matches .ok false

-- Exclusive ranges.
#guard check "a = 0 ... 10" 9 matches .ok true
#guard check "a = 0 ... 10" 10 matches .ok false

-- A bound may name a rule whose value is an integer, through names,
-- parentheses or `#0.n`.
#guard check "a = 0 .. top  top = max  max = (3)" 3 matches .ok true
#guard check "a = 0 .. top  top = max  max = (3)" 4 matches .ok false
#guard check "a = 0 .. top  top = #0.7" 7 matches .ok true
#guard problems "a = 0 .. a" == ["1:10: error: a is not defined as an integer, so it can't bound a range"]

/-! ## Float literal *values* (RFC 8610 §2.2.1)

§2.2.1: the value notation inherits integer (NR1) vs floating-point (NR2/NR3)
from C, so "the type `1` does not include any floating-point numbers while the
types `1e3` and `1.5` are both floating-point numbers and do not include any
integer numbers." These assert the *values*, not just that the spelling parses.
Encodings: half 1000.0 `f963d0`, half 1.5 `f93e00`, half 1.0 `f93c00`. -/

#guard checkEncoded "a = 1e3" "f963d0" matches .ok true
#guard checkEncoded "a = 1E3" "f963d0" matches .ok true
#guard check "a = 1e3" 1000 matches .ok false
#guard checkEncoded "a = 0x1.8p0" "f93e00" matches .ok true
#guard checkEncoded "a = 0x18p-4" "f93e00" matches .ok true
#guard checkEncoded "a = 1.0" "f93c00" matches .ok true
#guard check "a = 1.0" 1 matches .ok false

/-! ## Float literals and float ranges (ADR 0005)

A float literal stands for the double nearest to it, and data is compared with
that exactly, whatever width it was encoded with. -/

-- A literal matches a float with its value, whatever the width; not an int.
#guard check "a = 1.5" (half 0x3e00) matches .ok true
#guard check "a = 1.5" (double 0x3ff8000000000000) matches .ok true
#guard check "a = 1.5" 1 matches .ok false
#guard check "a = 1" (half 0x3c00) matches .ok false
-- `1.1` is the double nearest 1.1. The floats nearest 1.1 at narrower widths
-- are different numbers, so they don't match, nor fit under a bound of 1.1.
#guard check "a = 1.1" (double 0x3ff199999999999a) matches .ok true
#guard check "a = 1.1" (single 0x3f8ccccd) matches .ok false
#guard check "a = 1.1" (half 0x3c66) matches .ok false
#guard check "a = 0.0 .. 1.1" (double 0x3ff199999999999a) matches .ok true
#guard check "a = 0.0 .. 1.1" (single 0x3f8ccccd) matches .ok false
-- A value matches however it is encoded: 1.099609375 as a half or a double.
#guard check "a = 1.099609375" (half 0x3c66) matches .ok true
#guard check "a = 1.099609375" (double 0x3ff1980000000000) matches .ok true
-- Digits beyond a double's precision round away, as for any literal.
#guard check "a = 1.10000000000000000001" (double 0x3ff199999999999a) matches .ok true
-- A literal beyond the range of doubles is an error, not an infinity.
#guard check "a = 1e400" (double 0x7ff0000000000000) matches
  .error "1:5: error: 1e400 is beyond the range of a double-precision float"
#guard check "a = float .lt 1e400" (double 0) matches
  .error "1:15: error: 1e400 is beyond the range of a double-precision float"
-- Ranges of floats.
#guard check "a = 0.0 .. 1.0" (half 0x3800) matches .ok true
#guard check "a = 0.0 .. 1.0" (half 0x3e00) matches .ok false
#guard check "a = 0.5 ... 1.0" (half 0x3c00) matches .ok false
#guard check "a = 0.0 .. 1.0" (half 0x7e00) matches .ok false

end Rfc.Values
