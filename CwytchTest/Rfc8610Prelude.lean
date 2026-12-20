import Cwytch

/-!
# RFC 8610 Appendix D prelude (§3.3)

Conformance checks for every predefined type name in the standard prelude,
as written in RFC 8610 Appendix D (and summarised in §3.3). Each name gets
at least one positive and one meaningful negative case, kept independent so
an earlier failure can't mask a later one.

Float names follow RFC 8610 §2.2.3: `#7.25`/`26`/`27` name *value sets*
(the numbers representable at that precision), not the wire width a value
happened to be encoded with. Guards that single out that difference from a
width-only reading are marked in place.
-/

open Cwytch

namespace Rfc8610Prelude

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

/-- Decode `hex` as one CBOR item, then check it against `s`'s first rule. -/
def checkEncoded (s : String) (hex : String) : Except String Bool := do
  let bs ← match Resolve.decodeHex hex with
    | some b => pure b
    | none => .error s!"{hex} is not a valid hex byte string"
  let v ← (CBOR.decode (ByteArray.mk bs.toArray)).mapError toString
  check s v

/-! ## `any` (Appendix D `any = #`)

`any` matches every data item, so there is no negative case. -/

#guard check "a = any" (.tag 55799 (.array [1, "x", .null, (.bytes [])])) matches .ok true

/-! ## `uint`, `nint`, `int` (§3.3) -/

#guard check "a = [uint, uint]" (.array [0, 18446744073709551615]) matches .ok true
#guard check "a = [nint, int, int]" (.array [.nint 0, 5, (.nint 0)]) matches .ok true
#guard check "a = uint" (.nint 0) matches .ok false
#guard check "a = nint" 0 matches .ok false
#guard check "a = int" (.bool true) matches .ok false

/-! ## `bstr`/`bytes`, `tstr`/`text` (§3.3) -/

#guard check "a = [bytes, bstr, text, tstr]" (.array [.bytes [1, 2], (.bytes []), "x", ""]) matches .ok true
#guard check "a = bytes" "x" matches .ok false
#guard check "a = bstr" "x" matches .ok false
#guard check "a = text" (.bytes [1]) matches .ok false
#guard check "a = tstr" (.bytes [1]) matches .ok false

/-! ## `false`, `true`, `bool` (§3.3, `bool = false / true`) -/

#guard check "a = [false, bool]" (.array [.bool false, (.bool false)]) matches .ok true
#guard check "a = [true, bool]" (.array [.bool true, (.bool true)]) matches .ok true
#guard check "a = false" (.bool true) matches .ok false
#guard check "a = true" (.bool false) matches .ok false
#guard check "a = bool" .null matches .ok false

/-! ## `nil`/`null`, `undefined` (§3.3) -/

#guard check "a = [null, nil]" (.array [.null, .null]) matches .ok true
#guard check "a = undefined" .undefined matches .ok true
#guard check "a = null" .undefined matches .ok false
#guard check "a = nil" .undefined matches .ok false
#guard check "a = undefined" .null matches .ok false

/-! ## `number` (Appendix D `number = int / float`) -/

#guard check "a = [number, number]" (.array [1, (.nint 0)]) matches .ok true
#guard checkEncoded "a = number" "f93c00" matches .ok true
#guard check "a = number" "x" matches .ok false

/-! ## `string`, `array`, `map` are not predefined (Appendix D note) -/

#guard problems "a = string" == ["1:5: error: unknown rule string"]
#guard problems "a = array" == ["1:5: error: unknown rule array"]
#guard problems "a = map" == ["1:5: error: unknown rule map"]

/-! ## `tdate` (`#6.0(tstr)`)

Matching is purely schema-level: the prelude only pins the tag and that the
content is a text string, so any text -- even "not-a-date" -- matches. -/

#guard check "a = tdate" (.tag 0 "not-a-date") matches .ok true
#guard check "a = tdate" (.tag 0 1) matches .ok false
#guard check "a = tdate" (.tag 1 "not-a-date") matches .ok false

/-! ## `time` (`#6.1(number)`)

Accepts a tag-1 integer and a tag-1 half (`c1f93c00`), and rejects text. -/

#guard check "a = time" (.tag 1 1363896240) matches .ok true
#guard checkEncoded "a = time" "c1f93c00" matches .ok true
#guard check "a = time" (.tag 1 "text") matches .ok false

/-! ## `biguint`, `bignint`, `bigint`, `integer`, `unsigned` (Appendix D) -/

#guard check "a = [biguint, bignint]" (.array [.tag 2 (.bytes [1]), (.tag 3 (.bytes [0xff]))]) matches .ok true
#guard check "a = [bigint, integer, unsigned]" (.array [.tag 3 (.bytes []), (.tag 2 (.bytes [])), (.tag 2 (.bytes []))]) matches .ok true
#guard check "a = [integer, unsigned]" (.array [7, 5]) matches .ok true
#guard check "a = biguint" (.tag 2 1) matches .ok false
#guard check "a = bignint" (.tag 3 1) matches .ok false
#guard check "a = bigint" (.tag 4 (.bytes [])) matches .ok false
#guard check "a = biguint" (.tag 3 (.bytes [1])) matches .ok false
#guard check "a = integer" "x" matches .ok false
#guard check "a = unsigned" (.nint 0) matches .ok false

/-! ## `decfrac`, `bigfloat` (Appendix D)

Both are a tag around a two-element array `[exponent: int, mantissa: integer]`;
the wrong array arity, too, is a mismatch. -/

#guard check "a = [decfrac, bigfloat]" (.array [.tag 4 (.array [.nint 1, 5]), (.tag 5 (.array [.uint 1, (.nint 0)]))]) matches .ok true
#guard check "a = decfrac" (.tag 4 (.array [5])) matches .ok false
#guard check "a = bigfloat" (.tag 5 (.array [.uint 1])) matches .ok false
#guard check "a = decfrac" (.tag 4 (.array [.nint 1, "x"])) matches .ok false
#guard check "a = bigfloat" (.tag 6 (.array [.uint 1, (.nint 0)])) matches .ok false

/-! ## `eb64url`, `eb64legacy`, `eb16` (`#6.21`/`22`/`23`, content `any`) -/

#guard check "a = [eb64url, eb64legacy, eb16]" (.array [.tag 21 1, (.tag 22 1), (.tag 23 (.bytes []))]) matches .ok true
#guard check "a = eb64url" (.tag 22 1) matches .ok false
#guard check "a = eb64legacy" (.tag 21 1) matches .ok false
#guard check "a = eb16" (.tag 22 1) matches .ok false

/-! ## `encoded-cbor` (`#6.24(bstr)`)

The prelude does not add `.cbor`, so any byte string -- even `h'ff'`, which
is not valid CBOR -- matches inside tag 24. -/

#guard check "a = encoded-cbor" (.tag 24 (.bytes [0xff])) matches .ok true
#guard check "a = encoded-cbor" (.tag 24 "x") matches .ok false
#guard check "a = encoded-cbor" (.tag 23 (.bytes [0xff])) matches .ok false

/-! ## `uri`, `b64url`, `b64legacy`, `regexp`, `mime-message`, `cbor-any` -/

#guard check "a = [uri, regexp]" (.array [.tag 32 "not-a-uri", (.tag 35 "[")]) matches .ok true
#guard check "a = [b64url, b64legacy, mime-message]" (.array [.tag 33 "abc", (.tag 34 "abc"), (.tag 36 "mime")]) matches .ok true
#guard check "a = uri" (.tag 32 1) matches .ok false
#guard check "a = regexp" (.tag 35 1) matches .ok false
#guard check "a = b64url" (.tag 33 (.bytes [1])) matches .ok false
#guard check "a = b64legacy" (.tag 34 (.bytes [1])) matches .ok false
#guard check "a = mime-message" (.tag 36 1) matches .ok false
#guard check "a = cbor-any" (.tag 55799 1) matches .ok true
#guard check "a = cbor-any" (.tag 55798 1) matches .ok false

/-! ## Float names (`#7.25`/`26`/`27`, `float16-32`, `float32-64`, `float`)

Encodings: half 1.0 `f93c00`, single 1.0 `fa3f800000`, double 1.0
`fb3ff0000000000000`; single 0.1 `fa3dcccccd`, double 0.1 `fb3f9999999999999a`.

RFC 8610 §2.2.3: `#7.25`/`26`/`27` name *value sets* -- the numbers that can
be represented at that precision -- not the width a value happened to be
encoded with. So single-encoded 0.1 (`fa3dcccccd`) is not half-representable
but is float32 *and* float64, single-encoded 1.0 (`fa3f800000`) is still a
half-representable value, and so on. Wire width alone is not the
constraint. -/

#guard checkEncoded "a = float16" "f93c00" matches .ok true
#guard checkEncoded "a = float32" "fa3f800000" matches .ok true
#guard checkEncoded "a = float64" "fb3ff0000000000000" matches .ok true
#guard check "a = float16" 1 matches .ok false
#guard check "a = float32" 1 matches .ok false
#guard check "a = float64" 1 matches .ok false
#guard checkEncoded "a = float16" "fa3dcccccd" matches .ok false
#guard checkEncoded "a = float32" "fa3dcccccd" matches .ok true
-- RFC-correct; FAILS: `float64` here matches only double-width encodings,
-- not the whole `#7.27` value set (RFC 8610 §2.2.3).
#guard checkEncoded "a = float64" "fa3dcccccd" matches .ok true
#guard checkEncoded "a = float16" "fb3f9999999999999a" matches .ok false
#guard checkEncoded "a = float32" "fb3f9999999999999a" matches .ok false
#guard checkEncoded "a = float64" "fb3f9999999999999a" matches .ok true
-- RFC-correct; FAILS: 1.0 is half-representable whatever width encodes it,
-- but `float16` here matches only half-width encodings.
#guard checkEncoded "a = float16" "fa3f800000" matches .ok true
-- RFC-correct; FAILS: 1.0 is single-representable whatever width encodes it,
-- but `float32` here matches only single-width encodings.
#guard checkEncoded "a = float32" "f93c00" matches .ok true
#guard checkEncoded "a = float16-32" "f93c00" matches .ok true
#guard checkEncoded "a = float16-32" "fa3f800000" matches .ok true
-- RFC-correct; FAILS: 1.0 is in the half/single value union whatever width
-- encodes it, but `float16-32` here matches only half- or single-width.
#guard checkEncoded "a = float16-32" "fb3ff0000000000000" matches .ok true
#guard checkEncoded "a = float16-32" "fb3f9999999999999a" matches .ok false
#guard check "a = float16-32" 1 matches .ok false
#guard checkEncoded "a = float32-64" "fa3f800000" matches .ok true
#guard checkEncoded "a = float32-64" "fb3ff0000000000000" matches .ok true
-- RFC-correct; FAILS: 1.0 is in the single/double value union whatever width
-- encodes it, but `float32-64` here matches only single- or double-width.
#guard checkEncoded "a = float32-64" "f93c00" matches .ok true
#guard check "a = float32-64" 1 matches .ok false
#guard checkEncoded "a = float" "f93c00" matches .ok true
#guard checkEncoded "a = float" "fa3dcccccd" matches .ok true
#guard checkEncoded "a = float" "fb3f9999999999999a" matches .ok true
#guard check "a = float" 1 matches .ok false

end Rfc8610Prelude
