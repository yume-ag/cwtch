import CwtchTest.Rfc.Util

/-!
# Rules: definitions, extensions, sockets, generics and precedence

How rules are defined and combined (§3.1, Appendix C), sockets (§3.9),
generics (§3.10) and operator precedence (§3.11).
-/

open Cwtch Rfc

namespace Rfc.Rules

/-! ## A name stands for its definition (Appendix C) -/

#guard check "a = [b, c]  b = uint  c = tstr" (.array [1, "x"]) matches .ok true
-- `name = other` is a group when `other` is.
#guard check "a = [b]  b = c  c = (uint, tstr)" (.array [1, "x"]) matches .ok true
#guard check "a = [b]  b = (c)  c = (uint, tstr)" (.array [1, "x"]) matches .ok true

/-! ## Productive recursion (App C)

A rule may use itself behind a constructor (`[a]`): each step consumes one
layer of the value. -/

#guard check "a = 0 / [a]" 0 matches .ok true
#guard check "a = 0 / [a]" (.array [.array [.array [0]]]) matches .ok true
#guard check "a = 0 / [a]" 1 matches .ok false

/-! A group can't be a root (§2.2.4). -/

#guard check "a = (uint, tstr)" (.array [1, "x"]) matches
  .error "1:1: error: a is a group, so data can't be checked against it; use a type"

/-! ## Extension choices keep source order (App C)

"that choice is populated in the order the rules are given": the definition
with `=` first, then each extension. An extension before the `=` "makes the
right-hand side the first entry in the choice being created", so the name is
already defined, and a later `=` with a different expression is an error.
Cwtch reads it that way (a choice for the RFC's wording, rather than
taking the `=` as the first alternative). -/

#guard problems "a = [g]  g //= (uint)  g = (uint, tstr)" ==
  ["1:24: error: g is defined with = here, but already extended at line 1; the definition with = must come first"]
#guard check "a = [g]  g = (uint, tstr)  g //= (uint)" (.array [1, "x"]) matches .ok true

/-! `/=` and `//=` introduce a name that never had a `=`. -/

#guard check "a = [b, c]  b /= uint  c //= (tstr)" (.array [1, "x"]) matches .ok true

/-! Redefinition with `=` is only an error for a *different* expression. -/

#guard problems "a = uint  a = uint" == []
#guard problems "a = [* uint]  a = [ * uint ]" == []
#guard problems "g<t> = [t]  g<t> = [t]" == []
-- Comments, where they are and what they say, don't make another expression.
#guard problems "a = [ x: uint ; c\n ]\na = [ x: uint ; c\n ]" == []
#guard problems "a = [ x: uint ; c\n ]\na = [ x: uint ]" == []
#guard problems "a = { ; c\n x: uint, y: tstr }\na = { x: uint, ; d\n y: tstr }" == []
-- Nor does where a literal is.
#guard problems "a = 1 / [2]  a = 1 /\n [2]" == []
-- The same text with other parameter names is another definition.
#guard problems "g<t> = [t]  g<u> = [u]" == ["1:13: error: g is defined twice (first at line 1)"]
#guard problems "a = uint  a = tstr" == ["1:11: error: a is defined twice (first at line 1)"]
#guard problems "a = [ x: uint ; c\n ]\na = [ y: uint ; c\n ]" ==
  ["3:1: error: a is defined twice (first at line 1)"]
-- A literal is compared as it is spelled.
#guard problems "a = 1  a = 0x1" == ["1:8: error: a is defined twice (first at line 1)"]

/-! ## Undefined sockets are empty choices (§3.9)

A `$name` or `$$name` with no plugs is an empty choice, not an error: it
matches nothing. -/

#guard check "a = $x" 1 matches .ok false
#guard check "a = uint / $missing" 1 matches .ok true
#guard check "a = uint / $missing" "x" matches .ok false
#guard check "a = {? a: int, * $$ext}" (.map []) matches .ok true
#guard check "a = {a: int, $$ext}" (.map [("a", 1)]) matches .ok false
-- With nothing plugged in, `* $$ext` allows no further members.
#guard check "a = {? a: int, * $$ext}" (.map [("b", 1)]) matches .ok false
-- Plugging the socket later fills it in.
#guard check "a = {? a: int, * $$ext}  $$ext //= (b: uint)" (.map [("b", 1)]) matches .ok true

-- An undefined socket is not an unknown-name problem either.
#guard problems "a = [b]  b = $s" == []

/-! ## Generics (§3.10)

A parameter shadows an outer rule of the same name, within the generic rule. -/

#guard check "a = g<uint>  t = tstr  g<t> = t" 1 matches .ok true
#guard check "a = g<uint>  t = tstr  g<t> = t" "x" matches .ok false

/-! ## Generic parameters as range bounds (§3.10) -/

#guard check "a = ui<10>  ui<d> = [0 .. d, d]" (.array [3, 10]) matches .ok true
#guard check "a = ui<10>  ui<d> = [0 .. d, d]" (.array [11, 10]) matches .ok false
#guard check "a = ui<10>  ui<d> = [0 .. d, d]" (.array [3, 9]) matches .ok false
-- An integer rule as the argument.
#guard check "a = ui<m>  m = 5  ui<d> = [0 .. d, d]" (.array [5, 5]) matches .ok true
-- Exclusive, and with the parameter as the lower bound.
#guard check "a = r<3>  r<d> = 0 ... d" 3 matches .ok false
#guard check "a = r<3>  r<d> = d .. 9" 3 matches .ok true
#guard check "a = r<3>  r<d> = d .. 9" 2 matches .ok false
-- A parameter as the bound of a tag number (RFC 9682 §3.2).
#guard check "a = t<5>  t<d> = #6.<0 .. d>(uint)" (.tag 3 1) matches .ok true
#guard check "a = t<5>  t<d> = #6.<0 .. d>(uint)" (.tag 6 1) matches .ok false

/-! ## Generic arguments that are groups (§3.10) -/

-- RFC 8610's example.
def messages : String :=
  "messages = message<\"reboot\", \"now\"> / message<\"sleep\", 1..100>
   message<t, v> = {type: t, value: v}"
#guard check messages (.map [("type", "sleep"), ("value", 50)]) matches .ok true
#guard check messages (.map [("type", "reboot"), ("value", "later")]) matches .ok false

-- A group argument is spliced in where the parameter is a group entry.
#guard check "a = wrap<pair>  wrap<g> = [g, uint]  pair = (tstr, tstr)" (.array ["x", "y", 1]) matches .ok true
#guard check "a = wrap<pair>  wrap<g> = [g, uint]  pair = (tstr, tstr)" (.array ["x", 1]) matches .ok false
#guard check "a = [opt<pair>]  opt<g> = (? g)  pair = (tstr, tstr)" (.array []) matches .ok true
#guard check "m = {fields<core>}  fields<g> = (g, * tstr => any)  core = (a: uint)"
  (.map [("a", 1), ("b", 2)]) matches .ok true
-- Passed on to another generic rule.
#guard check "a = [outer<pair>]  outer<g> = (inner<g>)  inner<h> = (h, uint)  pair = (tstr)"
  (.array ["x", 1]) matches .ok true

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

end Rfc.Rules
