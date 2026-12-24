import CwtchTest.Util

/-!
# Annotated data, and why it fails

Each kind of failure, by the first failure it reports (a path into the data
and a reason), and one whole tree.
-/

open Cwtch CwtchTest

namespace ExplainTest

cddl Tx where
  tx = [inputs: [* input], fee: coin, ? memo: {* tstr => tstr}]
  input = [id: hash32, index: uint]
  hash32 = bytes .size 32
  coin = uint
  meta = {kind: "a" / "b", ? tags: [+ tstr], * tstr => any}
  sealed = #6.24(bytes .cbor input)
  either = [uint, uint] / {* uint => uint}
  loop = loop
  pairs = [+ (uint, tstr)]

def input (n : Nat := 32) (i : Nat := 0) : CBOR := .array [bytesN n, .uint i]

/-- The first failure for `v` against rule `rule`, as `path: reason`. -/
def first (rule : String) (v : CBOR) (fuel := defaultFuel) : String :=
  firstFailure { Tx with root := rule } v fuel

-- Valid data has no explanation (and `explain_eq_none` says so in general).
#guard first "tx" (.array [.array [input], 5]) == "valid"

-- `derive` builds the derivation of what the validator did, with its outcome.
#guard (deriveRoot { Tx with root := "tx" } (.array [.array [input], 5])).map (·.1) == some true
#guard (deriveRoot { Tx with root := "tx" } (.array [.array [input 31], 5])).map (·.1) == some false

-- A leaf that doesn't fit.
#guard first "tx" (.array [.array [input], "five"]) == "$[1]: expected uint"
-- A size.
#guard first "input" (input 31) == "$[0]: expected 32 bytes, found 31"
-- A leftover item is shown against the repetition it stopped.
#guard first "tx" (.array [.array [input, input 31 1], 5]) == "$[0][1][0]: expected 32 bytes, found 31"
-- An item after everything matched.
#guard first "tx" (.array [.array [], 5, .map [], 7]) == "$[3]: left over: the array should end before it"
-- An array that ends too early.
#guard first "tx" (.array [.array []]) ==
  "$: the array ends after 1 item, but expected 1 more fee: coin"
-- A missing map entry, and a cut.
#guard first "meta" (.map [("x", 1)]) == "$: missing kind: \"a\" / \"b\""
#guard first "meta" (.map [("kind", "c")]) == "$[\"kind\"]: expected \"a\" / \"b\""
-- A repetition inside a map member (whose key has a cut).
#guard first "meta" (.map [("kind", "a"), ("tags", .array [])]) ==
  "$[\"tags\"]: the array ends after 0 items, but expected 1 more tstr"
-- A member no entry picks.
#guard first "meta" (.map [("kind", "a"), (1, 2)]) ==
  "$[1]: not allowed: no entry of the map's group picks it"
-- Tags, and bytes holding CBOR.
#guard first "sealed" (.tag 25 (bytesN 1)) == "$: expected tag 24, found tag 25"
#guard first "sealed" (.tag 24 (.bytes [0xff])) ==
  "$#6.24: the bytes don't hold a CBOR item: byte 0: a break with no indefinite-length item to end"
#guard first "sealed" (.tag 24 (.bytes (CBOR.encode (input 31)))) ==
  "$#6.24<cbor>[0]: expected 32 bytes, found 31"
-- A key twice, wherever the map is, even where `any` matches it (ADR 0011).
#guard first "meta" (.map [("kind", "a"), ("x", .map [(1, 1), (1, 2)])]) ==
  "$[\"x\"]: the key 1 appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"
#guard first "meta" (.map [("kind", "a"), ("kind", "b")]) ==
  "$: the key \"kind\" appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"
#guard first "sealed" (.tag 24 (.bytes (CBOR.encode (.map [(1, 1), (1, 2)])))) ==
  "$#6.24<cbor>: the key 1 appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"
-- A long key is shortened.
#guard first "meta" (.map [("kind", "a"), ("x", .map [(.text (String.ofList (List.replicate 100 'k')), 1),
    (.text (String.ofList (List.replicate 100 'k')), 2)])]) ==
  "$[\"x\"]: the key \"kkkkkkkkkkkkkkkkkkkkkkkkkkkkk… appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"
-- Keys that are not atomic: floats by value across widths (0.0 and -0.0), and
-- maps whatever the order of their entries, among many atomic keys.
#guard first "meta" (.map [("kind", "a"),
    ("x", .map ((List.range 20).map (fun i => (CBOR.uint i, CBOR.null)) ++
      [(.float .half 0, 1), (.float .double 0x8000000000000000, 2)]))]) ==
  "$[\"x\"]: the key 0.0_1 appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"
#guard first "meta" (.map [("kind", "a"),
    ("x", .map [(.map ((List.range 20).map fun i => (CBOR.uint i, CBOR.uint i)), 1),
      (.map ((List.range 20).reverse.map fun i => (CBOR.uint i, CBOR.uint i)), 2)])]) |>.endsWith
  "appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"
-- 1 and 1.0 are different keys, and NaN is not equal to itself.
#guard (CBOR.dupKey? [(1, .null), (.float .half 0x3c00, .null)]).isNone
#guard (CBOR.dupKey? [(.float .half 0x7e00, .null), (.float .half 0x7e00, .null)]).isNone
#guard CBOR.keysDistinct ((List.range 5000).map fun i => (CBOR.uint i, CBOR.null))
#guard (CBOR.dupKey? ((List.range 5000).map (fun i => (CBOR.uint i, CBOR.null)) ++ [(4999, .null)])).isSome
-- A choice: the alternative with the data's shape is the one explained.
#guard first "either" (.array [1, "x"]) ==
  "$[1]: expected uint"
#guard first "either" "x" == "$: expected [uint, uint] / {* uint => uint}"
-- A repeated group that comes up short.
#guard first "pairs" (.array [1, 2]) == "$[1]: expected tstr"
-- A repeated group that stopped: its failed attempt says why the rest is left over.
#guard first "pairs" (.array [1, "x", 2, .null]) ==
  "$[2]: left over: a repetition of (uint, tstr) stopped here, as item 3 should be tstr"
-- 'this' when the attempt failed on the leftover item itself.
#guard first "pairs" (.array [1, "x", "y"]) ==
  "$[2]: left over: a repetition of (uint, tstr) stopped here, as this should be uint"

-- A rule that refers to itself without end.
#guard (first "loop" 1 (fuel := 64)).startsWith "$: out of fuel"

/-! ## A whole tree

Pruned to the parts that failed; `✓ …` and `· …` summarise the rest. -/

/--
info: ✗ $ […] (2 items) : tx = [inputs: [* input], fee: coin, ? memo: {* tstr => tstr}]  ← item 0 should be inputs: [* input]
  ✗ [0] […] (3 items) : [* input]  ← 2 items left over, from item 1
    ✓ … 1 more, matching
    ✗ [1] […] (2 items) : input = [id: hash32, index: uint]  ← left over: a repetition of input stopped here, as this doesn't match it
      ✗ [0] h'00000000000000000000000000000000000000… (31 bytes) : hash32 = bstr .size 32  ← expected 32 bytes, found 31
      · … 1 not checked
    ✗ [2] […] (2 items)  ← left over: the array should end before it
  · … 1 not checked
-/
#guard_msgs in
#eval IO.println ((explain Tx (.array [.array [input, input 31 1, input 32 2], 5])).map
  (·.prune.render) |>.getD "")

/-! A long run of parts that fail for the same reason shows the first three. -/

/--
info: ✗ $ […] (10 items) : a = [* tstr]  ← 10 items left over, from item 0
  ✗ [0] 1 : tstr  ← left over: a repetition of tstr stopped here, as this doesn't match it: expected tstr
  ✗ [1] 1  ← left over: the array should end before it
  ✗ [2] 1  ← left over: the array should end before it
  ✗ [3] 1  ← left over: the array should end before it
  ✗ … 6 more  ← left over: the array should end before it
-/
#guard_msgs in
#eval IO.println ((explain (schema "a = [* tstr]" "a") (.array ((List.range 10).map fun _ => 1))).map
  (·.prune.render) |>.getD "")

-- One more than are shown would take a line either way, so it is shown.
#guard ((explain (schema "a = [* tstr]" "a") (.array ((List.range 5).map fun _ => 1))).map
  (·.prune.children.length)) == some 5

/-! The whole annotated data, on success too. -/

/--
info: ✓ $ […] (2 items) : tx = [inputs: [* input], fee: coin, ? memo: {* tstr => tstr}]
  ✓ [0] […] (1 item) : [* input]
    ✓ [0] […] (2 items) : input = [id: hash32, index: uint]
      ✓ [0] h'00000000000000000000000000000000000000… (32 bytes) : hash32 = bstr .size 32
      ✓ [1] 0 : uint
  ✓ [1] 5 : coin = uint
-/
#guard_msgs in
#eval IO.println (annotate Tx (.array [.array [input], 5])).render

-- A map with a duplicate key says so.
#guard first "meta" (.map [("kind", "a"), ("kind", "b")]) ==
  "$: the key \"kind\" appears more than once: a map's keys must be distinct (RFC 8949 §5.6)"

end ExplainTest

namespace ExplainTest

cddl Ctl where
  rwxbits = uint .bits rwx
  rwx = &(r: 2, w: 1, x: 0)
  small = uint .and (0 .. 9)
  pair = ([uint, uint] .and [1, uint]) / tstr

#guard (explain Ctl 9).bind (·.firstFailure) == some ("$", "bit 3 is set, but rwx doesn't allow it")
#guard (explain { Ctl with root := "small" } 10).bind (·.firstFailure) == some ("$", "expected 0..9")
-- A choice shows the alternative the data has the shape of, controls and all.
#guard (explain { Ctl with root := "pair" } (.array [2, 3])).bind (·.firstFailure) == some ("$[0]", "expected 1")

end ExplainTest

namespace ExplainTest

/-! ## Float literals (ADR 0005)

A literal stands for the nearest double. When the data is the literal rounded
to a narrower width instead, the explanation says so. -/

cddl Reading where
  reading = {gain: 1.1, ? limit: 0.0 .. 2.5}

def gain (v : CBOR) : CBOR := .map [("gain", v)]

/-- The first failure for `v` against `Reading`. -/
def firstR (v : CBOR) : String := firstFailure Reading v

#guard firstR (gain (.float .double 0x3ff199999999999a)) == "valid"
#guard firstR (gain (.float .single 0x3f8ccccd)) ==
  "$[\"gain\"]: expected 1.1: this is the float32 nearest to it, but a literal stands for the nearest double, which is a different number"
#guard firstR (gain (.float .double 0x3ff8000000000000)) == "$[\"gain\"]: expected 1.1"
#guard firstR (.map [("gain", .float .double 0x3ff199999999999a), ("limit", .float .half 0x4200)]) ==
  "$[\"limit\"]: expected 0.0..2.5"

end ExplainTest
