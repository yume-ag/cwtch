import Cwytch

/-!
# RFC 8610 matching and rules

Bound RFC 8610 conformance checks for the corners the other test files don't
touch: recursive and socket rules, unwrapping tags, occurrence and map keys,
and the operator-precedence examples of §3.11. Every guard is cited to the
RFC (sections and Appendix C, "Matching Rules", passim).

Guards marked `-- RFC-correct; fails today:` assert the RFC's reading where
this build currently disagrees. They are intentional: a `.ok false` there is
a genuine non-match of a schema the resolver accepted, never the `.error`
that an unsupported or unknown rule gives.
-/

open Cwytch

namespace Rfc8610Matching

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-- The problems found in `s`. -/
def problems (s : String) : List String :=
  match Parse.parseFile s with
  | .ok f => (Resolve.resolve f.rules).problems.toList.map toString
  | .error e => [s!"parse error: {e}"]

/-- Decode the CBOR item in hex `h`, then check it against the first rule. -/
def checkEncoded (s : String) (h : String) : Except String Bool := do
  let some b := Resolve.decodeHex h | throw s!"not a hex byte string: {h}"
  let v ← (CBOR.decode (ByteArray.mk b.toArray)).mapError toString
  check s v

/-! ## Productive recursion (App C)

A rule may use itself behind a constructor (`[a]`): each step consumes one
layer of the value. -/

#guard check "a = 0 / [a]" 0 matches .ok true
#guard check "a = 0 / [a]" (.array [.array [.array [0]]]) matches .ok true
#guard check "a = 0 / [a]" 1 matches .ok false

/-! A group can't be a root (§2.2.4). -/

#guard check "a = (uint, tstr)" (.array [1, "x"]) matches
  .error "[1:1: error: a is a group, so data can't be checked against it; use a type]"

/-! ## Extension choices keep source order (App C)

"that choice is populated in the order the rules are given". `g //= (uint)`
before the `=` makes `(uint)` the first alternative, whose PEG lock-in leaves
`"x"` unconsumed. -/

#guard check "a = [g]  g //= (uint)  g = (uint, tstr)" (.array [1, "x"]) matches .ok false -- RFC-correct; fails today:
#guard check "a = [g]  g = (uint, tstr)  g //= (uint)" (.array [1, "x"]) matches .ok true

/-! `/=` and `//=` introduce a name that never had a `=`. -/

#guard check "a = [b, c]  b /= uint  c //= (tstr)" (.array [1, "x"]) matches .ok true

/-! Redefinition with `=` is only an error for a *different* expression. -/

#guard problems "a = uint  a = uint" == [] -- RFC-correct; fails today:
#guard problems "a = uint  a = tstr" == ["1:11: error: a is defined twice (first at line 1)"]

/-! ## Undefined sockets are empty choices (§3.9)

A `$name` or `$$name` with no plugs is an empty choice, not an error: it
matches nothing. -/

#guard check "a = $x" 1 matches .ok false -- RFC-correct; fails today:
#guard check "a = uint / $missing" 1 matches .ok true -- RFC-correct; fails today:
#guard check "a = uint / $missing" "x" matches .ok false -- RFC-correct; fails today:
#guard check "a = {? a: int, * $$ext}" (.map []) matches .ok true -- RFC-correct; fails today:
#guard check "a = {a: int, $$ext}" (.map [("a", 1)]) matches .ok false -- RFC-correct; fails today:

/-! ## Generics (§3.10)

A parameter shadows an outer rule of the same name, within the generic rule. -/

#guard check "a = g<uint>  t = tstr  g<t> = t" 1 matches .ok true
#guard check "a = g<uint>  t = tstr  g<t> = t" "x" matches .ok false

/-! `&` on a generic group turns its values into a choice (§2.2.2.2). -/

#guard check "a = &g<1>  g<t> = (x: t, y: 2)" 1 matches .ok true
#guard check "a = &g<1>  g<t> = (x: t, y: 2)" 2 matches .ok true
#guard check "a = &g<1>  g<t> = (x: t, y: 2)" 0 matches .ok false

/-! `&()` is an empty enumeration (§2.2.2.2), not an error; `()` is the empty
sequence (which matches the empty array). -/

#guard check "a = &()" 1 matches .ok false -- RFC-correct; fails today:
#guard check "a = [()]" (.array []) matches .ok true

/-! ## Unwrapping tags, and through aliases (§3.7)

`~` strips one layer: a tag's inner type, or the group of an array/map. -/

#guard check "a = [~t]  t = #6.1(uint)" (.array [1]) matches .ok true -- RFC-correct; fails today:
#guard check "a = [~t]  t = #6.1(uint)" (.array ["x"]) matches .ok false -- RFC-correct; fails today:
#guard check "a = [~u]  u = t  t = #6.1(uint)" (.array [1]) matches .ok true -- RFC-correct; fails today:
#guard check "a = [~hdr, uint]  hdr = base  base = [tstr, tstr]" (.array ["x", "y", 1])
  matches .ok true -- RFC-correct; fails today:
#guard check "a = {~hdr2, c: uint}  hdr2 = base2  base2 = {a: uint, b: tstr}"
  (.map [("a", 1), ("b", "x"), ("c", 2)]) matches .ok true -- RFC-correct; fails today:

/-! ## Occurrence (§3.2, §3.4)

No indicator means exactly once (`1*1`); `lo*hi` with `lo > hi` matches
nothing; bounds may be hex; array entry keys are documentation only. -/

#guard check "a = [uint]" (.array [1]) matches .ok true
#guard check "a = [uint]" (.array []) matches .ok false
#guard check "a = [2*1 uint]" (.array [1, 2]) matches .ok false
#guard check "a = [0x1*0x2 uint]" (.array [1, 2]) matches .ok true
#guard check "a = [0x1*0x2 uint]" (.array [1, 2, 3]) matches .ok false
#guard check "a = [n: uint, 1 => tstr]" (.array [1, "x"]) matches .ok true

/-! ## Maps (§3.5, §3.2, App C) -/

-- A byte string literal is a valid `:` key, distinct from text.
#guard check "a = {'k': uint}" (.map [(.bytes [0x6b], 1)]) matches .ok true
#guard check "a = {'k': uint}" (.map [("k", 1)]) matches .ok false
-- With `=>`, `name` is a type; with `:`, it is a bareword text key.
#guard check "a = {name => uint}  name = tstr" (.map [("anything", 1)]) matches .ok true
#guard check "a = {name: uint}  name = tstr" (.map [("name", 1)]) matches .ok true
#guard check "a = {name: uint}  name = tstr" (.map [("anything", 1)]) matches .ok false
-- A keyless entry can only match arrays, not maps (App C).
#guard check "a = {uint}" (.map [(1, 2)]) matches .ok false
-- A valid map has distinct keys (§3.2 / CBOR), so two `x`s never match.
#guard check "a = {* x: uint}" (.map [("x", 1), ("x", 2)]) matches .ok false -- RFC-correct; fails today:
-- §3.5.3's pathological example, resolved first-in-map-order (ADR 0004).
#guard check "a = {int => int, int => 6}" (.map [(3, 5), (4, 6)]) matches .ok true
-- Reversed member order fails: the first pick takes `(4, 6)`, leaving 5 ≠ 6.
#guard check "a = {int => int, int => 6}" (.map [(4, 6), (3, 5)]) matches .ok false
-- A range key and a `.size`-controlled byte-string key, via `=>`.
#guard check "a = {0 .. 10 => uint}" (.map [(5, 1)]) matches .ok true
#guard check "a = {0 .. 10 => uint}" (.map [(11, 1)]) matches .ok false
#guard check "a = {bstr .size 1 => uint}" (.map [(.bytes [1], 7)]) matches .ok true
#guard check "a = {bstr .size 1 => uint}" (.map [(.bytes [1, 2], 7)]) matches .ok false

/-! ## Operator precedence (§3.11)

`/` binds tighter than `?` and `+`; `..` tighter still, and `//` more weakly
than all of them (§3.11, Table 1). -/

def g2 : String := "t = {group2}  group2 = (? ab: a / b // cd: c / d)  a = 1  b = 2  c = 3  d = 4"
def g3 : String := "t = [group3]  group3 = (+ a / b / c)  a = 1  b = 2  c = 3"
def g4 : String := "t = [group4]  group4 = (+ a // b / c)  a = 1  b = 2  c = 3"

-- `group2`: `?` is on the first alternative only, so `{}` matches and an
-- uncovered `cd` does not.
#guard check g2 (.map []) matches .ok true
#guard check g2 (.map [("cd", 3)]) matches .ok false
-- `group3`: a repetition of the type choice `a / b / c`.
#guard check g3 (.array [1, 2, 3]) matches .ok true
#guard check g3 (.array []) matches .ok false
-- `group4`: a repeatable `a`, or a single `b`/`c`; the first locks in.
#guard check g4 (.array [2]) matches .ok true
#guard check g4 (.array [1, 2]) matches .ok false
-- `/` is looser than `..`: `1 / 10 .. 20` is `1 / (10 .. 20)`.
#guard check "a = 1 / 10 .. 20" 15 matches .ok true
#guard check "a = 1 / 10 .. 20" 5 matches .ok false

/-! ## Wire independence (§3.2, §3.8.1)

Matching is on the data model, not the encoding: a `uint` in a non-preferred
length, and an indefinite-length array, match exactly as the preferred forms. -/

#guard checkEncoded "a = uint .size 1" "190001" matches .ok true
#guard checkEncoded "a = [uint, [uint]]" "9f019f02ffff" matches .ok true

end Rfc8610Matching
