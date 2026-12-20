import CwytchTest.Rfc.Util

/-!
# Values and ranges

Literal values (§2.2.1) and ranges (§2.2.2.1). Integers and floats are
different kinds of number: `1` includes no float and `1.5` no integer, and a
range is between integers or between floats.
-/

open Cwytch Rfc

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

/-! ## Float literals and float ranges (ADR 0005) -/

-- A literal matches a float with its value, whatever the width; not an int.
#guard check "a = 1.5" (half 0x3e00) matches .ok true
#guard check "a = 1.5" (double 0x3ff8000000000000) matches .ok true
#guard check "a = 1.5" 1 matches .ok false
#guard check "a = 1" (half 0x3c00) matches .ok false
-- ADR 0005: a decimal stands for the float of that width nearest to it, so
-- 1.1 (not exact in binary) matches its encoding at any width. The RFC doesn't
-- say; the task "Floats are sets of values, not encoding widths" revisits it.
#guard check "a = 1.1" (double 0x3ff199999999999a) matches .ok true
#guard check "a = 1.1" (single 0x3f8ccccd) matches .ok true
#guard check "a = 0.0 .. 1.1" (double 0x3ff199999999999a) matches .ok true
-- Ranges of floats.
#guard check "a = 0.0 .. 1.0" (half 0x3800) matches .ok true
#guard check "a = 0.0 .. 1.0" (half 0x3e00) matches .ok false
#guard check "a = 0.5 ... 1.0" (half 0x3c00) matches .ok false
#guard check "a = 0.0 .. 1.0" (half 0x7e00) matches .ok false

end Rfc.Values
