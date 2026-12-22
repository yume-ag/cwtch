import CwtchTest.Rfc.Util

/-!
# Matching arrays and maps

Matching as Appendix A (PEG semantics, adopted in ADR 0004) and Appendix C
define it: greedy repetition, ordered choice, map picks and cuts; occurrence
indicators (§3.2) on entries and groups; maps (§3.5); and matching on the data
model rather than the encoding.
-/

open Cwtch Rfc

namespace Rfc.Matching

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
#guard check "a = {* x: uint}" (.map [("x", 1), ("x", 2)]) matches .ok false
-- Integer and float keys of the same value are different keys; floats of
-- different widths and the same value are the same key.
#guard check "a = {* any => any}" (.map [(1, 0), (.float .half 0x3c00, 0)]) matches .ok true
#guard check "a = {* any => any}" (.map [(.float .half 0x3c00, 0), (.float .double 0x3ff0000000000000, 0)]) matches .ok false
#guard check "a = {* any => any}" (.map [(.array [1, .map [("a", 0)]], 0), (.array [1, .map [("a", 0)]], 1)]) matches .ok false
-- A map with a key twice isn't valid CBOR (RFC 8949 §5.6), wherever it is,
-- whatever type matches it (ADR 0011): under `any`, `.eq`, `.ne` and in a key.
#guard check "a = any" (.map [(1, 1), (1, 2)]) matches .ok false
#guard check "a = [any]" (.array [.map [(1, 1), (1, 2)]]) matches .ok false
#guard check "a = #6.1(any)" (.tag 1 (.array [.map [("k", 0), ("k", 0)]])) matches .ok false
#guard check "a = any .ne 0" (.map [(1, 1), (1, 2)]) matches .ok false
#guard check "a = {* any => any}" (.map [(.map [(1, 1), (1, 2)], 0)]) matches .ok false
-- So is the content of a `.cbor` byte string.
#guard check "a = bstr .cbor any" (.bytes (CBOR.encode (.map [(1, 1), (1, 2)]))) matches .ok false
#guard check "a = bstr .cbor any" (.bytes (CBOR.encode (.map [(1, 1), (2, 2)]))) matches .ok true
-- §3.5.3's pathological example, resolved first-in-map-order (ADR 0004).
#guard check "a = {int => int, int => 6}" (.map [(3, 5), (4, 6)]) matches .ok true
-- Reversed member order fails: the first pick takes `(4, 6)`, leaving 5 ≠ 6.
#guard check "a = {int => int, int => 6}" (.map [(4, 6), (3, 5)]) matches .ok false
-- A range key and a `.size`-controlled byte-string key, via `=>`.
#guard check "a = {0 .. 10 => uint}" (.map [(5, 1)]) matches .ok true
#guard check "a = {0 .. 10 => uint}" (.map [(11, 1)]) matches .ok false
#guard check "a = {bstr .size 1 => uint}" (.map [(.bytes [1], 7)]) matches .ok true
#guard check "a = {bstr .size 1 => uint}" (.map [(.bytes [1, 2], 7)]) matches .ok false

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

/-! ## Wire independence (§3.2, §3.8.1)

Matching is on the data model, not the encoding: a `uint` in a non-preferred
length, and an indefinite-length array, match exactly as the preferred forms. -/

#guard checkEncoded "a = uint .size 1" "190001" matches .ok true
#guard checkEncoded "a = [uint, [uint]]" "9f019f02ffff" matches .ok true

/-! ## Ordered choice over recursive types is not exponential (ADR 0012)

An ordered choice whose alternatives begin with the same recursive part checks
that part again in each alternative, at every level of the data. The
validator remembers those checks per data item, so these finish at once; 60
levels deep, checking everything again would take longer than the universe's
age. -/

/-- `base` wrapped `n` times by `wrap`. -/
def nest (wrap : CBOR → CBOR) (base : CBOR) : Nat → CBOR
  | 0 => base
  | n + 1 => wrap (nest wrap base n)

/-- `[[[…[5, last]…, 1], 1]]`, `n` deep. -/
def deep (n : Nat) (last : Nat := 1) : CBOR :=
  nest (fun v => .array [v, 1]) (.array [5, .uint last]) n

#guard check "r = [g]  g = (x, 0 // x, 1)  x = [g] / int" (deep 60) matches .ok true
#guard check "r = [g]  g = (x, 0 // x, 1)  x = [g] / int" (deep 60 2) matches .ok false
#guard check "t = [t, 0] / [t, 1] / int" (deep 60) matches .ok true
#guard check "t = [t, 0] / [t, 1] / int" (deep 60 2) matches .ok false
-- The cycle runs through an inline array, not a rule of its own.
#guard check "r = [g]  g = ([g], 0 // [g], 1)" (nest (fun v => .array [v, 1]) (.array []) 60)
  matches .ok false
#guard check "r = [g]  g = ([g], 0 // [g], 1 // int)" (nest (fun v => .array [v, 1]) (.array [5]) 60)
  matches .ok true
-- Each embedded item is decoded once, and its checks are remembered apart
-- from the enclosing item's.
#guard check "t = [e, 0] / [e, 1] / int  e = bytes .cbor t"
  (nest (fun v => .array [.bytes (CBOR.encode v), 1]) 5 40) matches .ok true
#guard check "t = [e, 0] / [e, 1] / int  e = bytes .cbor t"
  (nest (fun v => .array [.bytes (CBOR.encode v), 1]) (.array [5, 2]) 40) matches .ok false

/-! ## The validator decides the semantics -/

example (S : Schema) (v : CBOR) : Valid S v ↔ ∃ fuel, validate S v fuel = true :=
  valid_iff_validate

end Rfc.Matching
