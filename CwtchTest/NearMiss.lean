import CwtchTest.Util
import CwtchTest.Conway

/-!
# Near misses
-/

open Cwtch Derivation NearMiss

namespace NearMissTest

/-! ## Paths and edits -/

/-- `[1, {"a": 24(h'830102f5')}]`: the tag holds `[1, 2, true]` as encoded CBOR. -/
def nested : CBOR :=
  .array [1, .map [("a", .tag 24 (.bytes [0x83, 0x01, 0x02, 0xf5]))]]

def toA : Path := [.item 1, .member 0 "a"]
def inner : Path := toA ++ [.tagged 24, .embedded false]

#guard Path.label (toA ++ [.tagged 24, .embedded false, .item 2]) == "$[1][\"a\"]#6.24<cbor>[2]"
#guard Path.label [] == "$"
#guard (valueAt? nested (inner ++ [.item 1])).map CBOR.toDiag == some "2"
#guard (valueAt? nested [.item 2]).isNone
#guard (valueAt? nested [.member 0 "a"]).isNone
-- Changing what the bytes hold encodes it again.
#guard (modifyAt (fun _ => some (.text "x")) nested (inner ++ [.item 2])).map CBOR.toDiag ==
  some "[1, {\"a\": 24(h'8301026178')}]"
#guard (modifyAt (dropItems 0 2) nested inner).map CBOR.toDiag == some "[1, {\"a\": 24(h'81f5')}]"
#guard (modifyAt (insertItems 3 [.null]) nested inner).map CBOR.toDiag == some "[1, {\"a\": 24(h'840102f5f6')}]"
#guard (modifyAt (dropItems 2 2) nested inner).isNone
-- What the bytes would hold has no encoding: no change.
#guard (modifyAt (fun _ => some (.uint (2 ^ 64))) nested (inner ++ [.item 0])).isNone
#guard (modifyAt untag nested toA).map CBOR.toDiag == some "[1, {\"a\": h'830102f5'}]"
#guard (modifyAt (dropMember 0) nested [.item 1]).map CBOR.toDiag == some "[1, {}]"
#guard (modifyAt (addMember "a" .null) nested [.item 1]).map CBOR.toDiag ==
  some "[1, {\"a\": 24(h'830102f5'), \"a\": null}]"
-- A sequence's items are encoded one after another.
#guard embed true (.array [1, 2]) |> (·.toDiag == "h'0102'")

/-! ## Places are paths, not labels

Labels shorten keys to 30 characters, so two keys that agree that far get the
same label. Where a near miss fails, from where it was changed, is worked out
on paths, which tell the members apart.
-/

def longKey (n : Nat) : CBOR := .text s!"a-rather-long-key-that-shares-a-prefix-{n}"

#guard Path.label [.member 0 (longKey 1)] == Path.label [.member 1 (longKey 2)]
#guard Path.label [.member 0 (longKey 1)] (full := true) == "$[\"a-rather-long-key-that-shares-a-prefix-1\"]"
#guard relation [.member 0 (longKey 1)] [.member 1 (longKey 2)] == .elsewhere
#guard relation [.member 0 (longKey 1)] [.member 0 (longKey 1)] == .at_
#guard relation [.item 1] [.item 1, .member 0 (longKey 1)] == .inside
#guard relation [.item 1, .tagged 24, .embedded false] [.item 1] == .above
#guard relation [.item 1] [.item 10] == .elsewhere

/-- A choice decided by the first member, whose key shares its first 30
characters with the second's. -/
def longKeys : Schema :=
  schema r#"m = { ("a-rather-long-key-that-shares-a-prefix-1" => 0,
    "a-rather-long-key-that-shares-a-prefix-2" => uint) //
    ("a-rather-long-key-that-shares-a-prefix-1" => 1,
    "a-rather-long-key-that-shares-a-prefix-2" => tstr) }"# "m"

-- Changing the first member's 0 to 1 takes the second choice, which fails at
-- the second member: elsewhere, though the two have the same label. Comparing
-- labels made it `at`.
#guard (nearMisses longKeys {} 1 20).cases.any fun c =>
  c.1.kind == "literal" && c.1.site.path.label == c.1.failure.1.label && c.1.relation == .elsewhere

/-! ## Sites -/

/-- The sites of the first value generated for `S`, as the label of each path
and the kind of target. -/
def siteList (S : Schema) (seed := 1) : List (String × String) :=
  match (Gen.generate S {} seed 1).valid[0]? with
  | some v => (sites (Gen.Generated.derivation v)).map fun s => (s.path.label, match s.target with
    | .kind _ => "kind" | .prim _ => "prim" | .control .. => "control" | .bits _ => "bits" | .cbor _ => "cbor"
    | .tag _ => "tag" | .arrRun .. => "arrRun" | .repRun .. => "repRun" | .arrEnd _ => "arrEnd"
    | .mapEntry .. => "mapEntry" | .mapEnd => "mapEnd")
  | none => []

#guard siteList (schema "a = [uint, tstr]" "a") ==
  [("$", "kind"), ("$[0]", "kind"), ("$[0]", "prim"), ("$", "arrRun"),
   ("$[1]", "kind"), ("$[1]", "prim"), ("$", "arrRun"), ("$", "arrEnd")]
#guard siteList (schema "t = #6.24(bstr .cbor [1])" "t") ==
  [("$", "kind"), ("$", "tag"), ("$#6.24", "kind"), ("$#6.24", "prim"), ("$#6.24", "cbor"),
   ("$#6.24<cbor>", "kind"), ("$#6.24<cbor>[0]", "kind"), ("$#6.24<cbor>[0]", "prim"),
   ("$#6.24<cbor>", "arrRun"), ("$#6.24<cbor>", "arrEnd")]
#guard siteList (schema "m = {a: uint}" "m") ==
  [("$", "kind"), ("$[\"a\"]", "kind"), ("$[\"a\"]", "prim"), ("$", "mapEntry"), ("$", "mapEnd")]
#guard (siteList (schema "r = [2*3 (uint, bool)]" "r")).contains ("$", "repRun")
#guard (siteList (schema "b = uint .bits (0..3)" "b")).contains ("$", "bits")

/-- Every site of each of `count` values generated for `S` is at a path into
the value. -/
def pathsResolve (S : Schema) (count : Nat) : Bool :=
  (Gen.generate S {} 3 count).valid.all fun v =>
    let ss := sites (Gen.Generated.derivation v)
    !ss.isEmpty && ss.all fun s => (valueAt? v.1 s.path).isSome

#guard pathsResolve (schema "p = {name: tstr, age: 0..150, ? email: tstr, * tstr => any}" "p") 20
#guard pathsResolve (schema "pd = big / [* pd] / {* pd => pd}\nbig = #6.2(bstr .size (0..64)) / int" "pd") 20
#guard pathsResolve (schema "s = bstr .cborseq [* uint]" "s") 10
#guard pathsResolve txBodySchema 5

/-! ## Near misses -/

/-- The kinds of near miss made for `S`, each once, in order of first appearance. -/
def kinds (S : Schema) (count := 40) : List String :=
  (nearMisses S {} 1 count).cases.toList.foldl (fun ks c => if ks.contains c.1.kind then ks else ks ++ [c.1.kind]) []

/-- Whether `count` near misses were made for `S`, every one refused by
`validate`. -/
def allRefused (S : Schema) (count : Nat) (seed := 1) (cfg : Gen.Config := {}) : Bool :=
  let n := nearMisses S cfg seed count
  n.cases.size == count && n.cases.all fun c => !validate S c.1.value

def has (S : Schema) (ks : List String) : Bool := ks.all (kinds S).contains

#guard allRefused (schema "p = {name: tstr, age: 0..150, ? email: tstr, * tstr => any}" "p") 40
-- Nested no deeper than 6, the values stay small enough to check quickly.
#guard allRefused (schema "pd = big / [* pd] / {* pd => pd}\nbig = #6.2(bstr .size (0..64)) / int" "pd") 40
  (cfg := { depth := 6 })
#guard allRefused txBodySchema 20

#guard has (schema "a = [uint, tstr]" "a") ["kind", "too-few", "too-many", "left-over"]
#guard has (schema "r = [2*3 (uint, bool)]" "r") ["too-few", "too-many"]
#guard has (schema "m = {1: uint, ? 2: tstr}" "m") ["missing", "not-allowed", "duplicate-key", "key"]
#guard has (schema "a = [0..9, \"x\", -1.5..2.5, int .lt 10, tstr .size (2..4)]" "a")
  ["below-range", "above-range", "literal", "comparison", "too-short", "too-long"]
#guard has (schema "a = tstr .regexp \"[a-c]+\"" "a") ["regexp"]
#guard has (schema "a = uint .bits (0..3)" "a") ["bits"]
#guard has (schema "a = float16" "a") ["float"]
#guard has (schema "a = #6.24(bstr .cbor uint)" "a") ["tag", "untagged", "cbor"]
-- Inside embedded CBOR: an integer of the other sign, encoded again.
#guard (nearMisses (schema "a = bstr .cbor [uint]" "a") {} 1 40).cases.any fun c =>
  c.1.failure.1.label == "$<cbor>[0]"
-- Each near miss of a simple record fails at the part changed, or inside it.
#guard (nearMisses (schema "p = {name: tstr, age: 0..150, ? email: tstr}" "p") {} 1 30).cases.all
  fun c => c.1.relation != .elsewhere
-- Changing which variant an array is makes it fail at a later item.
#guard (nearMisses (schema "r = [(0, uint) // (1, tstr)]" "r") {} 1 30).cases.any
  fun c => c.1.relation == .elsewhere
-- A rule with nothing to break: `any` matches every value.
#guard (nearMisses (schema "a = any" "a") {} 1 10).cases.isEmpty
-- What a seed gives is pinned, so a change to the near misses shows here.
#guard (nearMisses (schema "p = {name: tstr, age: 0..150}" "p") {} 4 3).cases.toList.map
    (fun c => (c.1.kind, c.1.value.toDiag)) ==
  [("above-range", r#"{"name": "a", "age": 151}"#),
    ("kind", r#"{"name": "5_c0Obu0éJm0vN", "age": h''}"#),
    ("key", r#"{"nam": "VVB0", "age": 0}"#)]

/-! ## Coverage -/

-- Only the lower end of `0..10` decides anything: above it, `uint` matches.
#guard let n := nearMisses (schema "a = 0..10 / uint" "a") {} 1 50
  n.missed.map (fun (a, _) => (a.rule, a.target, a.kind)) == [("a", "0..10", "above-range")] &&
  n.aims.any fun (a, c) => a.kind == "below-range" && 0 < c.kept

-- The counts add up to the run's.
#guard let n := nearMisses (schema "p = {name: tstr, age: 0..150, ? email: tstr, * tstr => any}" "p") {} 1 60
  let sum (f : Counts → Nat) := n.aims.foldl (· + f ·.2) 0
  sum (·.kept) == n.cases.size && sum (·.tried) == n.tally.tried && sum (·.absorbed) == n.tally.absorbed &&
  n.aims.all fun (_, c) => c.tried ≤ c.offered && c.kept + c.absorbed ≤ c.tried


/-! ## Large sizes -/

-- No integer wider than 8 bytes, and no string over `maxLen` bytes, is tried.
#guard (outside (.sizeIn 0 1000000000) (.uint 5)).isEmpty
#guard (outside (.sizeIn 1 1000000000) (.text "a")).map CBOR.toDiag == ["\"\""]
#guard (outside (.sizeIn 1000000 1000000) (.text "a")).isEmpty
#guard (outside (.sizeIn 2 1000000000) (.bytes [1, 2])).map CBOR.toDiag == ["h'01'"]
#guard (nearMisses (schema "a = uint .size 1000000000" "a") {} 1 5).cases.size == 5

/-! ## Writable in place -/

-- A mutation can be written exactly when the value it builds can be.
#guard
  let root : CBOR := .array [.array [1], .map [("a", .tag 1 2)]]
  let s (p : Path) : Site := { path := p, target := .mapEnd, rule := none }
  let deep := (List.range (CBOR.maxDepth - 2)).foldl (fun v _ => CBOR.array [v]) (.uint 0)
  [([], .uint 0), ([.item 0, .item 0], .uint (2 ^ 64)), ([.item 1, .member 0 "a"], deep),
   ([.item 1, .member 0 "a"], .array [deep]), ([.item 0], .array [deep])].all fun (p, w) =>
    (Mutation.of root ((valueAt? root p).getD .null) (s p) "x" fun _ => some w).map (Gen.writable ·.value.get) ==
      ((modifyAt (fun _ => some w) root p).toList.filter Gen.writable).map fun _ => true
end NearMissTest
