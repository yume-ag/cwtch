import Cwytch

/-!
# RFC 8610 §3.8.6: `.lt`, `.le`, `.gt`, `.ge`, `.eq`, `.ne` and `.default`

Conformance checks for the comparison, equality and default controls. These
assert the meaning published in RFC 8610 §3.8.6 (not later erratum): ordering
is defined only for numeric types, `.eq`/`.ne` compare text and byte strings
bytewise, and at the top level numeric comparisons use numeric value (so
integer `1` and float `1.0` are equal); only numbers nested in arrays, maps or
tags additionally require both to be integers or both to be floats; and
`.default` is `.ne` in disguise, so a value equal to the default must not be
sent.
-/

open Cwytch

namespace Rfc8610Compare

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-- Resolve `s`, then hex-decode `h`, CBOR-decode it and validate. -/
def checkEncoded (s : String) (h : String) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  let bytes ← match Resolve.decodeHex h with
    | some b => pure (ByteArray.mk b.toArray)
    | none => Except.error s!"{h} is not hex"
  let v ← (CBOR.decode bytes).mapError toString
  return validate S v

/-- Whether `s` parses as a CDDL file. -/
def parses (s : String) : Bool :=
  match Parse.parseFile s with
  | .ok _ => true
  | .error _ => false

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

/-! ## `.default` implies `.ne` (RFC 8610 §3.8.6)

`timer` allows a missing `displayed-step`, and any value over 0 except the
default `1`; the default itself must not be sent. -/

#guard check "timer = { time: uint, ? displayed-step: (number .gt 0) .default 1 }"
  (.map [("time", 5)]) matches .ok true
#guard check "timer = { time: uint, ? displayed-step: (number .gt 0) .default 1 }"
  (.map [("time", 5), ("displayed-step", 2)]) matches .ok true
#guard check "timer = { time: uint, ? displayed-step: (number .gt 0) .default 1 }"
  (.map [("time", 5), ("displayed-step", 1)]) matches .ok false

end Rfc8610Compare
