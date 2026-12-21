import CwtchTest.Rfc.Util

/-!
# Comparisons: .lt, .le, .gt, .ge, .eq, .ne and .default

§3.8.6. Ordering is defined only for numbers, and the controller is a single
value. At the top level numbers compare by value (integer `1` equals float
`1.0`); nested in arrays, maps or tags they must also both be integers or
both floats. Text and byte strings compare bytewise. `.default` implies
`.ne`: the default value is not sent.
-/

open Cwtch Rfc

namespace Rfc.Compare

/-! ## Ordering `.lt`/`.le` (RFC 8610 §3.8.6)

A value below the bound matches, the bound itself and above do not. `int`
takes negative integers (`nint`) too. -/

#guard check "a = int .lt 10" 9 matches .ok true
#guard check "a = int .lt 10" 10 matches .ok false -- the bound itself
#guard check "a = int .lt 10" 11 matches .ok false
#guard check "a = int .lt 10" (CBOR.ofInt (-1)) matches .ok true -- nint below
#guard check "a = int .le 10" 10 matches .ok true
#guard check "a = int .le 10" 11 matches .ok false
#guard check "a = int .gt 0" 1 matches .ok true
#guard check "a = int .gt 0" 0 matches .ok false -- the bound itself
#guard check "a = int .gt 0" (CBOR.ofInt (-1)) matches .ok false
#guard check "a = int .ge 0" 0 matches .ok true
#guard check "a = int .ge 0" (CBOR.ofInt (-1)) matches .ok false

-- `.lt`, `.le`, `.gt`, `.ge` (§3.8.6).
#guard check "a = int .lt 3" 2 matches .ok true
#guard check "a = int .lt 3" 3 matches .ok false
#guard check "a = int .ge -2" (.ofInt (-2)) matches .ok true
#guard check "a = int .gt -2" (.ofInt (-2)) matches .ok false
#guard check "a = uint .le max  max = 9" 9 matches .ok true
#guard check "a = uint .le 9" "9" matches .ok false
-- `.eq` and `.ne`, on integers, text, bytes and booleans.
#guard check "a = int .ne 0" 0 matches .ok false
#guard check "a = int .ne 0" 1 matches .ok true
#guard check "a = tstr .eq \"on\"" "on" matches .ok true
#guard check "a = tstr .eq \"on\"" "off" matches .ok false
#guard check "a = tstr .ne \"on\"" "off" matches .ok true
#guard check "a = bstr .ne h'00'" (.bytes [0]) matches .ok false
#guard check "a = bool .ne false" (.bool true) matches .ok true

/-! ## Ordering on floats (RFC 8610 §3.8.6)

Half-precision encodings of `1.0` (`f93c00`), `1.5` (`f93e00`) and `10.0`
(`f94900`). -/

#guard checkEncoded "a = float .lt 10.0" "f93c00" matches .ok true
#guard checkEncoded "a = float .lt 10.0" "f93e00" matches .ok true
#guard checkEncoded "a = float .lt 10.0" "f94900" matches .ok false
#guard checkEncoded "a = float .le 10.0" "f94900" matches .ok true
#guard checkEncoded "a = float .ge 10.0" "f94900" matches .ok true
#guard checkEncoded "a = float .ge 10.0" "f93e00" matches .ok false
#guard checkEncoded "a = float .gt 10.0" "f94900" matches .ok false
#guard checkEncoded "a = float .gt 1.0" "f93e00" matches .ok true

def speed : String := "speed = number .ge 0"
#guard check speed 3 matches .ok true
#guard check speed (half 0x3800) matches .ok true
#guard check speed (half 0xb800) matches .ok false
#guard check speed (half 0x7c00) matches .ok true
#guard check speed (half 0x7e00) matches .ok false
#guard check speed (half 0x8000) matches .ok true
-- NaN satisfies only `.ne`.
#guard check "a = float .ne 1.5" (half 0x7e00) matches .ok true
#guard check "a = float .ne 1.5" (half 0x3e00) matches .ok false
#guard check "a = float .lt 2.5" (half 0x4000) matches .ok true

/-! ## Ordering is only for numeric types, of a single value (RFC 8610 §3.8.6)

Ordering is undefined when the target isn't numeric, and the controller must
be a single value. -/

#guard check "a = tstr .lt 5" "x" matches .error _
#guard check "a = uint .lt int" 3 matches .error _
-- Both controllers above are well-formed CDDL, so the error above comes from
-- resolving them, not from a parse failure.
#guard parses "a = tstr .lt 5" && parses "a = uint .lt int"

/-! ## Numeric `.eq`/`.ne` (RFC 8610 §3.8.6)

At the top level numeric values compare by value, so integer `1` and float
`1.0` (`f93c00`) are equal; only nested in arrays, maps or tags are they
also required to be the same kind. -/

-- Unequal values fail `.eq` and satisfy `.ne`; equality is not always true.
#guard checkEncoded "a = number .eq 2" "01" matches .ok false
#guard checkEncoded "a = number .eq 1.0" "01" matches .ok true
#guard checkEncoded "a = number .ne 1.0" "01" matches .ok false
#guard checkEncoded "a = number .ne 1.0" "f93c00" matches .ok false
#guard checkEncoded "a = number .ne 2" "01" matches .ok true
#guard checkEncoded "a = number .eq 1" "f93c00" matches .ok true

/-! ## Text and byte string `.eq`/`.ne` (RFC 8610 §3.8.6)

Strings compare bytewise, and a text string is never equal to a byte string. -/

#guard check "a = tstr .eq \"a\"" "a" matches .ok true
#guard check "a = tstr .eq \"a\"" "b" matches .ok false
#guard check "a = bstr .eq h'61'" (.bytes [0x61]) matches .ok true
#guard check "a = bstr .eq h'61'" (.bytes [0x62]) matches .ok false
#guard check "a = tstr .ne \"a\"" "b" matches .ok true
#guard check "a = tstr .eq h'61'" "a" matches .ok false

/-! ## Simple values (RFC 8610 §3.8.6)

Simple values match when they are the same value. -/

#guard check "a = bool .eq false" false matches .ok true
#guard check "a = bool .eq false" true matches .ok false
#guard check "a = bool .ne true" false matches .ok true
#guard check "a = bool .ne true" true matches .ok false
#guard check "a = null .eq null" .null matches .ok true
#guard check "a = undefined .eq undefined" .undefined matches .ok true

/-! ## Array, map and tag `.eq`/`.ne` (RFC 8610 §3.8.6)

Arrays compare pairwise, in order; maps by their key/value pairs regardless of
order; tagged values by tag and content. -/

#guard check "a = [* uint] .eq [1, 2]" (.array [1, 2]) matches .ok true
#guard check "a = [* uint] .eq [1, 2]" (.array [2, 1]) matches .ok false
#guard check "a = [* uint] .eq [1, 2]" (.array [1, 3]) matches .ok false
#guard check "a = [* uint] .eq [1, 2]" (.array [1]) matches .ok false

#guard check "a = {* tstr => uint} .eq {x: 1, y: 2}" (.map [("x", 1), ("y", 2)]) matches .ok true
#guard check "a = {* tstr => uint} .eq {x: 1, y: 2}" (.map [("y", 2), ("x", 1)]) matches .ok true
#guard check "a = {* tstr => uint} .eq {x: 1, y: 2}" (.map [("x", 1), ("y", 3)]) matches .ok false
#guard check "a = {* tstr => uint} .eq {x: 1, y: 2}" (.map [("x", 1)]) matches .ok false

#guard check "a = any .eq #6.1(1)" (.tag 1 1) matches .ok true
#guard check "a = any .eq #6.1(1)" (.tag 55799 1) matches .ok false
#guard check "a = any .eq #6.1(1)" (.tag 1 2) matches .ok false

/-! ## Nested numeric equality (RFC 8610 §3.8.6)

Numbers inside arrays, maps and tags are equal when their value is equal and
both are integers or both floats: `[1.0]` matches but `[1]` doesn't. -/

#guard checkEncoded "a = [* number] .eq [1.0]" "81f93c00" matches .ok true
#guard checkEncoded "a = [* number] .eq [1.0]" "8101" matches .ok false
#guard checkEncoded "a = {x: number} .eq {x: 1.0}" "a16178f93c00" matches .ok true
#guard checkEncoded "a = {x: number} .eq {x: 1.0}" "a1617801" matches .ok false
#guard checkEncoded "a = #6.1(number) .eq #6.1(1.0)" "c1f93c00" matches .ok true
#guard checkEncoded "a = #6.1(number) .eq #6.1(1.0)" "c101" matches .ok false

/-! ## Cross-width float equality (RFC 8610 §3.8.6)

A float value equals its double encoding whatever width it was written in: a
`1.0` controller matches a double `1.0`, and `.ne` rejects it; nested, both
leaves are floats so `[1.0]` still matches a double-encoded `1.0`. -/

#guard checkEncoded "a = number .eq 1.0" "fb3ff0000000000000" matches .ok true
#guard checkEncoded "a = number .ne 1.0" "fb3ff0000000000000" matches .ok false
#guard checkEncoded "a = [* number] .eq [1.0]" "81fb3ff0000000000000" matches .ok true

/-! ## Non-singleton / wrong-target controllers (RFC 8610 §3.8.6, §3.8.4)

`.eq`/`.ne` need a controller that is a single value (§3.8.6: "a value given
as a right-hand-side type (containing just that single value)"); `.cborseq`
needs a byte-string target (§3.8.4). -/

-- The three spellings below are valid CDDL syntax, so the errors they yield
-- are schema errors, not parser regressions.
#guard parses "a = uint .eq (1 / 2)" && parses "a = uint .ne (1 / 2)" &&
  parses "a = tstr .cborseq [uint]"

#guard check "a = uint .eq (1 / 2)" 1 matches .error _
#guard check "a = uint .ne (1 / 2)" 1 matches .error _

/-! ## `.default` implies `.ne` (RFC 8610 §3.8.6)

`timer` allows a missing `displayed-step`, and any value over 0 except the
default `1`; the default itself must not be sent. -/

#guard check "timer = { time: uint, ? displayed-step: (number .gt 0) .default 1 }"
  (.map [("time", 5)]) matches .ok true
#guard check "timer = { time: uint, ? displayed-step: (number .gt 0) .default 1 }"
  (.map [("time", 5), ("displayed-step", 2)]) matches .ok true
#guard check "timer = { time: uint, ? displayed-step: (number .gt 0) .default 1 }"
  (.map [("time", 5), ("displayed-step", 1)]) matches .ok false

-- `.default` permits nondefault values; its implied `.ne` rejects the default
-- itself, as the timer above shows.
#guard check "a = uint .default 3" 4 matches .ok true

end Rfc.Compare

namespace Rfc.Compare

/-! ## More of §3.8.6 -/

-- Anything that isn't the value is not equal to it: `.ne` holds for other kinds.
#guard check "a = any .ne 1" "x" matches .ok true
#guard check "a = any .ne 1" (.float .half 0x3c00) matches .ok false
#guard check "a = any .ne \"x\"" (.bytes [0x78]) matches .ok true
-- A map controller with an integer key, in any order, and nested tags.
#guard check "a = any .eq {1: \"a\", \"b\": [#6.1(2)]}" (.map [("b", .array [.tag 1 2]), (1, "a")]) matches .ok true
#guard check "a = any .eq {1: \"a\", \"b\": [#6.1(2)]}" (.map [("b", .array [.tag 1 3]), (1, "a")]) matches .ok false
-- `.default` with a structured default.
#guard check "a = {? p: [* uint] .default [0, 0]}" (.map [("p", .array [0, 0])]) matches .ok false
#guard check "a = {? p: [* uint] .default [0, 0]}" (.map [("p", .array [0, 1])]) matches .ok true
-- The integer rule a controller names.
#guard check "a = uint .ne zero  zero = 0" 0 matches .ok false
-- Any rule with a single value, through names and parentheses.
#guard check "a = tstr .eq on  on = \"on\"" "on" matches .ok true
#guard check "a = tstr .eq on  on = \"on\"" "off" matches .ok false
#guard check "a = tstr .eq x  x = y  y = (\"on\")" "on" matches .ok true
#guard check "a = tstr .eq x  x = y  y = (\"on\")" "off" matches .ok false
#guard check "a = {? p: [* uint] .default origin}  origin = [0, 0]"
  (.map [("p", .array [0, 0])]) matches .ok false
-- What isn't a single value, or a target that isn't a number.
#guard problems "a = uint .eq (1 / 2)" ==
  ["1:11: error: .eq needs a single value as its controller: a number, a text or byte string, true, false, null, undefined, or an array, map or tag of them"]
#guard problems "a = tstr .lt 5" == ["1:11: error: .lt is only defined for numbers"]
#guard problems "a = int .lt 5" == []

end Rfc.Compare
