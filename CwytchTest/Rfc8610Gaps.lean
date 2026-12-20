import Cwytch

/-!
# RFC 8610 gaps from the audit, bounded

This is one final bounded module from a completed RFC 8610 audit. It pins the
exact missing corners the other `Rfc8610*` files don't touch yet, each guard
cited to its section. All conformance here is against the *original* RFC 8610
text, with no later erratum folded in (notably the nested numeric-equality
reading of §3.8.6).

Guards marked `RFC-correct; fails today:` state the RFC reading where this
build currently disagrees. They are intentional: a `.ok false` there is a
successful resolution+decode followed by a non-match, never the `.error` an
unsupported or unknown rule gives; a `.error _` there is a schema that the RFC
rejects at resolution time even though the implementation today resolves it
(or the reverse).
-/

open Cwytch

namespace Rfc8610Gaps

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-- Resolve `s`, then hex-decode `h`, CBOR-decode it and validate.
Malformed hex is an error, not a decode. -/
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
  (Parse.parseFile s).isOk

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

/-! ## `.size` (RFC 8610 §3.8.1)

The controller is a type, so `(1 / 3)` names two allowed sizes; a
`0 ... 0` range is empty (the upper bound is excluded), and the target is
only a byte/text string or uint (§3.8.1). -/

-- A choice controller: lengths 1 and 3 match, 2 does not.
#guard check "a = bstr .size (1 / 3)" (.bytes [0x01]) matches .ok true -- RFC-correct; fails today:
#guard check "a = bstr .size (1 / 3)" (.bytes [0x01, 0x02, 0x03]) matches .ok true -- RFC-correct; fails today:
#guard check "a = bstr .size (1 / 3)" (.bytes [0x01, 0x02]) matches .ok false -- RFC-correct; fails today:
-- An exclusive `0 ... 0` is empty, so even the empty byte string is rejected
-- (no Nat-underflow reading that would turn it into `.size 0`).
#guard check "a = bstr .size (0 ... 0)" (.bytes []) matches .ok false -- RFC-correct; fails today:

-- `.size` is not defined for nint, array or map targets: those are invalid
-- schemas (a resolution error), not schemas that match nothing.
#guard check "a = nint .size 1" (.nint 0) matches .error _ -- RFC-correct; fails today:
#guard check "a = [uint] .size 1" (.array [1]) matches .error _ -- RFC-correct; fails today:
#guard check "a = {x: uint} .size 1" (.map [("x", 1)]) matches .error _ -- RFC-correct; fails today:
-- The three previous errors are schema-level, not parse failures: all three
-- target spellings are valid CDDL syntax.
#guard parses "a = nint .size 1" && parses "a = [uint] .size 1" &&
  parses "a = {x: uint} .size 1"

/-! ## Type-position tag unwrap `~` (RFC 8610 §3.7, App C)

`~` strips one layer of a tag type too, not only of an array/map group:
`~t` for `t = #6.1(uint)` is `uint` (cf. `field4: ~time` with `time = #6.1(number)`). -/

#guard check "a = ~t  t = #6.1(uint)" 1 matches .ok true -- RFC-correct; fails today:
#guard check "a = ~t  t = #6.1(uint)" "x" matches .ok false -- RFC-correct; fails today:

/-! ## `.regexp` is XSD (RFC 8610 §3.8.3)

XSD regular expressions have no `^`/`$` anchors: they are ordinary characters
(matching the whole string is implicit), and `\w` is every character except
Unicode punctuation, separators, and Other — so connector punctuation is *not*
a word character, but symbols and letters such as `é` are. -/

#guard check "a = tstr .regexp \"^a$\"" "^a$" matches .ok true
#guard check "a = tstr .regexp \"^a$\"" "a" matches .ok false
#guard check "a = tstr .regexp \"\\\\w\"" "é" matches .ok true

/-! ## Cross-width float equality (RFC 8610 §3.8.6)

A float value equals its double encoding whatever width it was written in: a
`1.0` controller matches a double `1.0`, and `.ne` rejects it; nested, both
leaves are floats so `[1.0]` still matches a double-encoded `1.0`. -/

#guard checkEncoded "a = number .eq 1.0" "fb3ff0000000000000" matches .ok true
#guard checkEncoded "a = number .ne 1.0" "fb3ff0000000000000" matches .ok false
#guard checkEncoded "a = [* number] .eq [1.0]" "81fb3ff0000000000000" matches .ok true -- RFC-correct; fails today:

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
#guard check "a = tstr .cborseq [uint]" "x" matches .error _ -- RFC-correct; fails today:

/-! ## `/` vs `.ctrl` precedence (RFC 8610 §3.11, Table 1)

`.ctrl` (precedence 7) binds tighter than `/` (precedence 6), so
`0 / uint .ge 5` is `0 / (uint .ge 5)`, whereas `(0 / uint) .ge 5`
applies `.ge 5` to the whole choice. -/

-- `0 / uint .ge 5`: the first arm `0` matches 0; a uint must be at least 5.
#guard check "a = 0 / uint .ge 5" 0 matches .ok true
#guard check "a = 0 / uint .ge 5" 4 matches .ok false
#guard check "a = 0 / uint .ge 5" 5 matches .ok true
-- `(0 / uint) .ge 5`: the whole numeric choice is compared to 5, so 0 and 4
-- fail and only 5 (or more) matches. `0` is what discriminates the grouping.
#guard check "a = (0 / uint) .ge 5" 0 matches .ok false
#guard check "a = (0 / uint) .ge 5" 4 matches .ok false
#guard check "a = (0 / uint) .ge 5" 5 matches .ok true

end Rfc8610Gaps
