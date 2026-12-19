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
