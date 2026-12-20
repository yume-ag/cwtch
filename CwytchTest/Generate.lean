import CwytchTest.Util
import CwytchTest.Conway

/-!
# Generating valid data
-/

open Cwytch

namespace GenerateTest

def schema (src : String) (rule : String) : Schema :=
  match schemaOfText src (root := some rule) with
  | .ok S => S
  | .error _ => { rules := [], root := rule }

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

-- The same seed gives the same values; another seed, others.
#guard run (schema "a = [* (uint, tstr)]" "a") 3 10 == run (schema "a = [* (uint, tstr)]" "a") 3 10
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

-- A Conway transaction body.
#guard allValid txBodySchema 3

end GenerateTest
