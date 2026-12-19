import Cwytch

/-!
# RFC 8610 core: ranges, occurrence, `.size` and tags

A small first batch of RFC 8610 conformance checks for corners the other
test files don't touch yet.
-/

open Cwytch

namespace Rfc8610Core

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-! ## Ranges (RFC 8610 §2.2.2.1)

`..` includes both bounds; `...` excludes the upper bound. -/

-- The upper bound of an inclusive range matches.
#guard check "a = 1 .. 3" 3 matches .ok true

-- "If the lower bound exceeds the upper bound, the resulting type is the
-- empty set": its lower value doesn't match.
#guard check "a = 3 .. 1" 3 matches .ok false

/-! ## Occurrence (RFC 8610 §3.2)

`*2` allows zero to two, `2*` two or more, and `0*0` exactly zero. -/

-- `*2`: two items fit the upper bound.
#guard check "a = [*2 uint]" (.array [1, 2]) matches .ok true
-- `*2`: three items do not.
#guard check "a = [*2 uint]" (.array [1, 2, 3]) matches .ok false
-- `2*`: one item is below the lower bound.
#guard check "a = [2* uint]" (.array [1]) matches .ok false
-- `2*`: two items, the minimum, match.
#guard check "a = [2* uint]" (.array [1, 2]) matches .ok true
-- `0*0`: the empty array is allowed.
#guard check "a = [0*0 uint]" (.array []) matches .ok true
-- `0*0`: a single item does not fit.
#guard check "a = [0*0 uint]" (.array [1]) matches .ok false

/-! ## `.size` counts UTF-8 bytes (RFC 8610 §3.8.1)

A text string's size is its length in UTF-8 bytes, so `"é"` is two. -/

#guard check "a = tstr .size 2" "é" matches .ok true
#guard check "a = tstr .size 1" "é" matches .ok false

/-! ## Tags (RFC 8610 §3.6)

`#6.256(uint)` matches a tag whose number is 256. -/

#guard check "a = #6.256(uint)" (.tag 256 (.uint 1)) matches .ok true
#guard check "a = #6.256(uint)" (.tag 255 (.uint 1)) matches .ok false

end Rfc8610Core