import CwtchTest.Util
import CwtchTest.Conway

/-!
# Generating valid data
-/

open Cwtch

namespace GenerateTest

/-- The encodings of what generating gives: kept, refused, unknown, failed. -/
def run (S : Schema) (seed count : Nat) : List (List UInt8) × Nat × Nat × Nat :=
  let g := Gen.generate S {} seed count
  (g.valid.toList.map (CBOR.encode ·.1), g.refused.size, g.unknown.size, g.failed)

/-- Every value kept is one `validate` accepts, and there are `count` of them. -/
def allValid (S : Schema) (count : Nat) (seed := 7) : Bool :=
  let g := Gen.generate S {} seed count
  g.valid.size == count && g.valid.all (validate S ·.1)

#guard allValid (schema "a = [* (uint, tstr)]" "a") 20
#guard allValid (schema "p = {name: tstr, age: 0..150, ? email: tstr, * tstr => any}" "p") 20
#guard allValid (schema "t = #6.258([+ uint]) / [* bool]" "t") 20
#guard allValid (schema "h = bstr .size 32\nc = uint .size 8" "h") 5
#guard allValid (schema "c = uint .size 8" "c") 20
#guard allValid (schema "pd = big / [* pd] / {* pd => pd}\nbig = #6.2(bstr .size (0..64)) / int" "pd") 20
#guard allValid (schema "f = float16 / float32 / float64 / 1.5" "f") 20
#guard allValid (schema "s = #7.0 / #7.19 / #7.22 / #7.23" "s") 4

/-! Controls -/

#guard allValid (schema "a = tstr .size (3..5)" "a") 10
#guard allValid (schema "a = uint .size 2" "a") 10
#guard allValid (schema "a = int .lt 10" "a") 10
#guard allValid (schema "a = (int .gt -5) .and (int .lt 5)" "a") 6
#guard allValid (schema "a = bstr .cbor [uint, tstr]" "a") 10
#guard allValid (schema "a = bstr .cborseq [* uint]" "a") 10
#guard allValid (schema "a = tstr .regexp \"[a-z]+@[a-z]+\\\\.com\"" "a") 10
#guard allValid (schema "a = tstr .regexp \"[0-9]{4}-[0-9]{2}\"" "a") 10
#guard allValid (schema "a = tstr .regexp \"\\\\p{Lu}\\\\p{Nd}?(x|y)*\"" "a") 10
#guard allValid (schema "a = uint .ne 0" "a") 10
#guard allValid (schema "a = float .lt 1.5" "a") 10
#guard allValid (schema "a = -1.5..2.5" "a") 9
-- Exactly the values there are: 0 to 3, and the eight sets of three flags.
#guard allValid (schema "a = uint .le 3" "a") 4
#guard allValid (schema "a = uint .bits flags\nflags = &(r: 0, w: 1, x: 2)" "a") 8
#guard allValid (schema "a = bstr .bits (0..15)" "a") 10

-- What a seed gives is pinned, so a change to the generator shows here;
-- another seed gives other values.
#guard (Gen.generate (schema "a = [* (uint, tstr)]" "a") {} 3 2).valid.toList.map (·.1.toDiag) ==
  [r#"[630, "n2hta3.1uBo O2Q4😀nuBt7H0", 9526257829005983278, "ZjR", 4294967296, "YY"]"#,
    r#"[4294967295, "imgpek"]"#]
#guard run (schema "a = [* (uint, tstr)]" "a") 3 10 != run (schema "a = [* (uint, tstr)]" "a") 4 10

-- Built the generative way, every non-empty candidate leaves the last `uint`
-- nothing, as the greedy `*` takes them all: the PEG reading refuses them.
#guard match run (schema "a = [* uint, uint]" "a") 1 5 with
  | ([], refused, 0, _) => refused > 0
  | _ => false

-- Only two values match, so only two are kept.
#guard (run (schema "x = (1 / 2 / 3) .and (2 / 3 / 4)" "x") 1 5).1.length == 2

-- An empty choice builds nothing.
#guard match run (schema "e = &()" "e") 1 3 with
  | ([], 0, 0, failed) => failed > 0
  | _ => false

-- `.size` builds the kind of item the type it restricts is, so no attempt is
-- wasted on text or integers for a byte string.
#guard match run (schema "h = bytes .size 32\nk = h" "k") 1 20 with
  | (vs, 0, 0, 0) => vs.length == 20
  | _ => false

-- A Conway transaction body.
#guard allValid txBodySchema 3

-- A large `.size`: strings are cut down to `maxLen` bytes, integers to 8.
#guard let g := Gen.generate (schema "a = bytes .size (0..1000000000)" "a") {} 1 10
  g.valid.size == 10 && g.valid.all fun v => match v.1 with
    | .bytes b => b.length ≤ Gen.maxLen
    | _ => false
#guard (Gen.generate (schema "a = uint .size 1000000000" "a") {} 1 10).valid.size == 10
-- A string longer than `maxLen` builds nothing.
#guard (Gen.generate (schema "a = tstr .size 1000000" "a") {} 1 3).valid.isEmpty

-- Out of steps, not depth: 2^9 integers take more than 2000 steps, and fewer
-- than 20000.
#guard let S := schema "r = g<g<g<g<g<g<g<g<g<uint>>>>>>>>>\ng<a> = [a, a]" "r"
  let g := Gen.generate S { depth := 1000, steps := 2000 } 1 1
  g.valid.isEmpty && g.outOfSteps == g.failed && 0 < g.failed &&
    (Gen.generate S { depth := 1000, steps := 20000 } 1 1).valid.size == 1

end GenerateTest
