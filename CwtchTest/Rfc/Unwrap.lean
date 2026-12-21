import CwtchTest.Rfc.Util

/-!
# Unwrapping and choices from groups

`~` (§3.7) strips one layer from an array, map or tag; `&` (§2.2.2.2) makes
a type choice from the values of a group.
-/

open Cwtch Rfc

namespace Rfc.Unwrap

/-! ## Unwrapping (§3.7) -/

-- `~` splices the group inside an array or map into another group.
#guard check "a = [~b, uint]  b = [tstr, tstr]" (.array ["x", "y", 1]) matches .ok true
#guard check "a = [~b, uint]  b = [tstr, tstr]" (.array ["x", 1]) matches .ok false
#guard check "a = {~base, c: uint}  base = {a: uint, b: tstr}"
  (.map [("a", 1), ("b", "x"), ("c", 2)]) matches .ok true
-- RFC 8610's example: a header shared by two messages.
#guard check "basic-msg = [~basic-header, payload: bstr]  basic-header = [field1: int, field2: text]"
  (.array [1, "x", .bytes []]) matches .ok true
-- With generic arguments.
#guard check "a = [~pair<uint, tstr>]  pair<x, y> = [x, y]" (.array [1, "x"]) matches .ok true
#guard check "a = [~pair<uint, tstr>]  pair<x, y> = [x, y]" (.array ["x", 1]) matches .ok false
-- A rule that is just `~b` is a group.
#guard check "a = [c, uint]  c = ~b  b = [tstr]" (.array ["x", 1]) matches .ok true

/-! ## Type-position tag unwrap `~` (RFC 8610 §3.7, App C)

`~` strips one layer of a tag type too, not only of an array/map group:
`~t` for `t = #6.1(uint)` is `uint` (cf. `field4: ~time` with `time = #6.1(number)`). -/

#guard check "a = ~t  t = #6.1(uint)" 1 matches .ok true
#guard check "a = ~t  t = #6.1(uint)" "x" matches .ok false

/-! ## Unwrapping tags, and through aliases (§3.7)

`~` strips one layer: a tag's inner type, or the group of an array/map. -/

#guard check "a = [~t]  t = #6.1(uint)" (.array [1]) matches .ok true
#guard check "a = [~t]  t = #6.1(uint)" (.array ["x"]) matches .ok false
#guard check "a = [~u]  u = t  t = #6.1(uint)" (.array [1]) matches .ok true
#guard check "a = [~hdr, uint]  hdr = base  base = [tstr, tstr]" (.array ["x", "y", 1])
  matches .ok true
#guard check "a = {~hdr2, c: uint}  hdr2 = base2  base2 = {a: uint, b: tstr}"
  (.map [("a", 1), ("b", "x"), ("c", 2)]) matches .ok true
-- RFC 8610 Appendix C's `field4: ~time`: the number inside the time tag.
#guard check "a = {field4: ~time}" (.map [("field4", 1363896240)]) matches .ok true
#guard check "a = {field4: ~time}" (.map [("field4", .tag 1 1363896240)]) matches .ok false
-- A rule that is just `~t`, for a tag `t`, is a type.
#guard check "a = u / tstr  u = ~t  t = #6.1(uint)" 1 matches .ok true
-- In parentheses, and through a name for a tag of the prelude.
#guard check "a = [~t]  t = (#6.1(tstr))" (.array ["x"]) matches .ok true
#guard check "a = [~t]  t = (#6.1(tstr))" (.array [1]) matches .ok false
#guard check "a = ~t  t = (#6.1(tstr))" "x" matches .ok true
#guard check "a = [~t]  t = time" (.array [1]) matches .ok true
#guard check "a = [~t]  t = time" (.array ["x"]) matches .ok false
-- Through instances of generic rules: a rule that is `~` of a tag is a type,
-- wherever the tag comes from.
#guard check "a = {k: u}  u = ~y  y = tagged<uint>  tagged<t> = #6.1(t)"
  (.map [("k", 1)]) matches .ok true
#guard check "a = {k: u}  u = ~y  y = tagged<uint>  tagged<t> = #6.1(t)"
  (.map [("k", .tag 1 1)]) matches .ok false
#guard check "a = {k: u}  u = ~y  y = id<#6.1(uint)>  id<t> = t" (.map [("k", 1)]) matches .ok true
#guard check "a = {k: u}  u = ~y  y = id<z>  id<t> = (t)  z = #6.1(uint)"
  (.map [("k", 1)]) matches .ok true
#guard check "a = {k: u}  u = ~tagged<uint>  tagged<t> = #6.1(t)" (.map [("k", 1)]) matches .ok true
-- ... and `~` of an array through one is still a group.
#guard check "a = [u]  u = ~y  y = arr<uint>  arr<t> = [* t]" (.array [1, 2]) matches .ok true
-- Something else still can't be unwrapped.
#guard problems "a = [~b]  b = uint / tstr" == ["1:7: error: b is not an array, a map or a tag, so it can't be unwrapped"]
#guard problems "a = [~b]  b = (uint, tstr)" == ["1:7: error: b is not an array, a map or a tag, so it can't be unwrapped"]
-- Names that lead back to themselves.
#guard problems "a = [~t]  t = u  u = t" == ["1:7: error: ~t refers to itself"]

/-! ## Choices from groups (§3.10) -/

-- RFC 8610's example.
#guard check "terminal-color = &basecolors
  basecolors = (black: 0, red: 1, green: 2, yellow: 3, blue: 4, magenta: 5, cyan: 6, white: 7)"
  3 matches .ok true
#guard check "terminal-color = &basecolors  basecolors = (black: 0, red: 1)" 2 matches .ok false
#guard check "a = &(x: \"on\", y: \"off\")" "off" matches .ok true
#guard check "a = &(x: \"on\", y: \"off\")" "dim" matches .ok false
-- Through group references and choices.
#guard check "a = &(b // c: 9)  b = (x: 1, y: 2)" 9 matches .ok true

/-! `&` on a generic group turns its values into a choice (§2.2.2.2). -/

#guard check "a = &g<1>  g<t> = (x: t, y: 2)" 1 matches .ok true
#guard check "a = &g<1>  g<t> = (x: t, y: 2)" 2 matches .ok true
#guard check "a = &g<1>  g<t> = (x: t, y: 2)" 0 matches .ok false

/-! `&()` is an empty enumeration (§2.2.2.2), not an error; `()` is the empty
sequence (which matches the empty array). -/

#guard check "a = &()" 1 matches .ok false
#guard check "a = uint / &()" 1 matches .ok true
#guard check "a = [()]" (.array []) matches .ok true

end Rfc.Unwrap
