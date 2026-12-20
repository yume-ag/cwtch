import Cwytch

/-!
# Matching as RFC 8610 defines it

Greedy repetition, ordered choice, map picks and cuts (ADR 0004), with
RFC 8610's own examples where it has them.
-/

open Cwytch

namespace PegTest

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-! ## Repetition is greedy (Appendix A) -/

-- "`*a a` never can match anything".
#guard check "a = [* uint, uint]" (.array [1, 2]) matches .ok false
#guard check "a = [* uint, uint]" (.array [1]) matches .ok false
#guard check "a = [? uint, uint]" (.array [1]) matches .ok false
#guard check "a = [? uint, uint]" (.array [1, 2]) matches .ok true
#guard check "a = [* uint, tstr]" (.array [1, 2, "x"]) matches .ok true
-- A bounded repetition stops at its bound, and what follows must match the rest.
#guard check "a = [1*2 uint, * tstr]" (.array [1, 2, "x"]) matches .ok true
#guard check "a = [1*2 uint, * tstr]" (.array [1, 2, 3]) matches .ok false
#guard check "a = [2*3 uint]" (.array [1]) matches .ok false

/-! ## Choice is ordered (Appendix A) -/

-- `A = "a" / "a" "b"`: the second alternative never matches.
#guard check "a = [uint // uint, tstr]" (.array [1, "x"]) matches .ok false
#guard check "a = [uint, tstr // uint]" (.array [1, "x"]) matches .ok true
#guard check "a = [uint, tstr // uint]" (.array [1]) matches .ok true
-- A failing alternative is not tried again after a later part fails.
#guard check "a = [(uint // uint, uint), tstr]" (.array [1, 2, "x"]) matches .ok false

/-! ## Map picks (§3.5.3) -/

-- The wildcard takes `"a"` first, so the specific entry finds nothing.
#guard check "a = {* tstr => any, \"a\" => uint}" (.map [("a", 1)]) matches .ok false
#guard check "a = {\"a\" => uint, * tstr => any}" (.map [("a", 1), ("b", 2)]) matches .ok true
-- Members are picked in any order, and every member must be picked.
#guard check "a = {1 => uint, 0 => uint}" (.map [(0, 1), (1, 2)]) matches .ok true
#guard check "a = {0 => uint}" (.map [(0, 1), (1, 2)]) matches .ok false
-- Repeated entries with interleaved keys.
def interleaved (n : Nat) (bad : Bool := false) : CBOR :=
  .map ((List.range n).flatMap fun i =>
    [(.text s!"k{i}", .uint i), (.uint i, if bad && i + 1 == n then .text "x" else .uint i)])
#guard check "a = {* tstr => uint, * uint => uint}" (interleaved 50) matches .ok true
#guard check "a = {* tstr => uint, * uint => uint}" (interleaved 50 (bad := true)) matches .ok false

/-! ## Cuts (§3.5.4) -/

def nonsense : CBOR := .map [("optional-key", "nonsense")]

-- Without a cut, the wildcard takes the member the first entry rejected.
#guard check "e = {? \"optional-key\" => int, * tstr => any}" nonsense matches .ok true
-- With a cut, written `^ =>` or `:`, or as a bareword key, the map fails.
#guard check "e = {? \"optional-key\" ^ => int, * tstr => any}" nonsense matches .ok false
#guard check "e = {? \"optional-key\": int, * tstr => any}" nonsense matches .ok false
#guard check "e = {? optional-key: int, * tstr => any}" nonsense matches .ok false
#guard check "e = {? optional-key: int, * tstr => any}" (.map [("optional-key", 1), ("x", 2)])
  matches .ok true
-- A cut fails the whole map: the other choice isn't tried.
#guard check "a = {(\"a\": uint) // (\"a\": tstr)}" (.map [("a", "x")]) matches .ok false
#guard check "a = {(\"a\" => uint) // (\"a\" => tstr)}" (.map [("a", "x")]) matches .ok true
-- §3.5.3's example, with integers for numbers.
#guard check "v = {? fritz: int, * text => int}" (.map [("fritz", 1), ("x", 2)]) matches .ok true
#guard check "v = {? fritz: int, * text => int}" (.map [("fritz", "a")]) matches .ok false

/-! ## The validator decides the semantics -/

example (S : Schema) (v : CBOR) : Valid S v ↔ ∃ fuel, validate S v fuel = true :=
  valid_iff_validate

end PegTest

namespace PegTest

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

end PegTest

namespace PegTest

/-! ## Occurrence indicators on groups -/

-- Greedy, as for single entries.
#guard check "a = [* (uint, tstr)]" (.array [1, "a", 2, "b"]) matches .ok true
#guard check "a = [* (uint, tstr)]" (.array [1, "a", 2]) matches .ok false
#guard check "a = [+ (uint, tstr)]" (.array []) matches .ok false
#guard check "a = [2*2 pair]  pair = (uint, tstr)" (.array [1, "a", 2, "b"]) matches .ok true
#guard check "a = [2*2 pair]  pair = (uint, tstr)" (.array [1, "a"]) matches .ok false
-- A group that fails part way consumes nothing.
#guard check "a = [? (uint, tstr), uint]" (.array [5]) matches .ok true
-- A group that matches nothing ends the repetition.
#guard check "a = [* (? uint)]" (.array [1, 2, 3]) matches .ok true
#guard check "a = [* (? uint)]" (.array []) matches .ok true
#guard check "a = [+ (? uint), tstr]" (.array ["x"]) matches .ok true
-- On unwrapped arrays.
#guard check "a = [* ~p]  p = [uint, tstr]" (.array [1, "a", 2, "b"]) matches .ok true
-- In maps.
#guard check "m = {+ e}  e = (tstr => uint)" (.map [("a", 1), ("b", 2)]) matches .ok true
#guard check "m = {? (a: uint, b: uint)}" (.map [("a", 1), ("b", 2)]) matches .ok true
#guard check "m = {? (a: uint, b: uint)}" (.map [("a", 1)]) matches .ok false
#guard check "m = {? (a: uint, b: uint)}" (.map []) matches .ok true
-- A cut inside a repeated group fails the whole map.
#guard check "m = {* (a: uint), * tstr => any}" (.map [("a", "x")]) matches .ok false

end PegTest

namespace PegTest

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

end PegTest

namespace PegTest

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

end PegTest

namespace PegTest

/-! ## Control operators (§3.8) -/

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
-- `.default` implies `.ne`: RFC 8610's timer.
def timer : String := "timer = {time: uint, ? displayed-step: (int .gt 0) .default 1}"
#guard check timer (.map [("time", 5), ("displayed-step", 2)]) matches .ok true
#guard check timer (.map [("time", 5), ("displayed-step", 1)]) matches .ok false
#guard check timer (.map [("time", 5)]) matches .ok true
-- `.and` and `.within` (§3.8.5): both.
#guard check "a = uint .and (0 .. 9)" 7 matches .ok true
#guard check "a = uint .and (0 .. 9)" 10 matches .ok false
def within : String :=
  "message = $message .within message-structure
   message-structure = [message_type, * message_option]
   message_type = 0..255
   message_option = any
   $message /= [3, dough: text, topping: [* text]]
   $message /= [4, noodles: text, sauce: text, parmesan: bool]"
#guard check within (.array [3, "thin", .array ["basil"]]) matches .ok true
#guard check within (.array [5, "x"]) matches .ok false
-- `.bits` (§3.8.2): RFC 8610's examples.
def rwx : String := "rwxbits = uint .bits rwx  rwx = &(r: 2, w: 1, x: 0)"
#guard check rwx 7 matches .ok true
#guard check rwx 8 matches .ok false
def tcp : String :=
  "tcpflagbytes = bstr .bits flags
   flags = &(fin: 8, syn: 9, rst: 10, psh: 11, ack: 12, urg: 13, ece: 14, cwr: 15, ns: 0) / (4..7)"
#guard check tcp (.bytes [0x90, 0x6d]) matches .ok true
#guard check tcp (.bytes []) matches .ok true
#guard check tcp (.bytes [0x02]) matches .ok false
#guard check tcp (.bytes [0, 0, 1]) matches .ok false

end PegTest

namespace PegTest

/-! ## `.regexp` (§3.8.3) -/

-- RFC 8610's example.
def nai : String := "nai = tstr .regexp \"[A-Za-z0-9]+@[A-Za-z0-9]+(\\\\.[A-Za-z0-9]+)+\""
#guard check nai "foo@example.org" matches .ok true
#guard check nai "foo@example" matches .ok false
-- The whole string must match; `^` and `$` are ordinary characters.
#guard check "a = tstr .regexp \"ab\"" "xaby" matches .ok false
#guard check "a = tstr .regexp \"\\\\d{3}-\\\\d{4}\"" "555-0100" matches .ok true
#guard check "a = tstr .regexp \"\\\\w+\"" "a_b" matches .ok false
#guard check "a = tstr .regexp \"a+\"" (.bytes [0x61]) matches .ok false

end PegTest

namespace PegTest

/-! ## Floats (ADR 0005) -/

def half (bits : Nat) : CBOR := .float .half bits
def single (bits : Nat) : CBOR := .float .single bits
def double (bits : Nat) : CBOR := .float .double bits

-- Float precision constrains the value set, not the encoded width (§2.2.3).
#guard check "a = float16" (half 0x3e00) matches .ok true
#guard check "a = float16" (single 0x3fc00000) matches .ok true
#guard check "a = float" (double 0x3ff8000000000000) matches .ok true
#guard check "a = number" 3 matches .ok true
#guard check "a = number" "3" matches .ok false
-- A literal matches a float with its value, whatever the width; not an int.
#guard check "a = 1.5" (half 0x3e00) matches .ok true
#guard check "a = 1.5" (double 0x3ff8000000000000) matches .ok true
#guard check "a = 1.5" 1 matches .ok false
#guard check "a = 1" (half 0x3c00) matches .ok false
-- A decimal stands for the float of that width nearest to it: 1.1 is not
-- exact in binary, but the encoding of 1.1 matches it.
#guard check "a = 1.1" (double 0x3ff199999999999a) matches .ok true
#guard check "a = 1.1" (single 0x3f8ccccd) matches .ok true
#guard check "a = 0.0 .. 1.1" (double 0x3ff199999999999a) matches .ok true
-- Ranges of floats.
#guard check "a = 0.0 .. 1.0" (half 0x3800) matches .ok true
#guard check "a = 0.0 .. 1.0" (half 0x3e00) matches .ok false
#guard check "a = 0.5 ... 1.0" (half 0x3c00) matches .ok false
#guard check "a = 0.0 .. 1.0" (half 0x7e00) matches .ok false
-- RFC 8610's `speed = number .ge 0`.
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
-- `time` is a tagged number.
#guard check "a = time" (.tag 1 (double 0x41d8b0a2b7c00000)) matches .ok true

end PegTest
