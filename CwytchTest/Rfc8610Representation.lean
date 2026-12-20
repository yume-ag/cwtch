import Cwytch

/-!
# RFC 8610 representation types: `#`, `#mt`, `#mt.ai`, `#6.n(type)`

Conformance checks for the representation-type notation of RFC 8610 §2.2.3,
the tag form of §3.6, and the matching rules they rest on (Appendix C). Each
guard asserts what RFC 8610 says. Where a representation type is not lowered
yet, the resolver reports "not supported yet" and the guard fails: those
failures are intentional (they mark the unsupported type), not the expected
result. The only representation types that *should* be an error are `#8` and
`#9`, whose DIGIT is not one of CBOR's eight major types (0 through 7).

Encodings used below: simple `e0`/`f0`/`f8ff`, `false` `f4`, half/single/
double `1.0` as `f93c00`/`fa3f800000`/`fb3ff0000000000000`, half `Infinity`
`f97c00` and half `NaN` `f97e00` (RFC 8949 §3.3, major type 7). `#7.24`
denotes the extended simple values 32..255.
-/

open Cwytch

namespace Rfc8610Representation

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-- Whether the representation syntax parses before schema rejection. -/
def parses (s : String) : Bool := (Parse.parseFile s).isOk

/-- Resolve `s`, then hex-decode `h`, CBOR-decode it and validate. -/
def checkEncoded (s : String) (h : String) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  let bytes ← match Resolve.decodeHex h with
    | some b => pure (ByteArray.mk b.toArray)
    | none => Except.error s!"{h} is not hex"
  let v ← (CBOR.decode bytes).mapError toString
  return validate S v

/-! ## `#` (any, RFC 8610 §2.2.3)

`#` denotes every data item in the CBOR data model; there is no negative. -/

#guard check "a = #" (.uint 0) matches .ok true
#guard check "a = #" (.tag 55799 (.array [1, "x"])) matches .ok true

/-! ## Major types `#0` .. `#5` are the core types (Appendix D)

Each of the first six major types accepts its own shape and rejects a
representative item of another major type. (`uint` is `#0`, `nint` `#1`,
`bstr` `#2`, `tstr` `#3`, an array `#4`, a map `#5`.) -/

#guard check "a = #0" (.uint 23) matches .ok true
#guard check "a = #0" (.nint 0) matches .ok false
#guard check "a = #0" (.text "0") matches .ok false
#guard check "a = #1" (.nint 0) matches .ok true
#guard check "a = #1" (.uint 0) matches .ok false
#guard check "a = #2" (.bytes [1, 2]) matches .ok true
#guard check "a = #2" (.text "") matches .ok false
#guard check "a = #3" (.text "hi") matches .ok true
#guard check "a = #3" (.bytes []) matches .ok false
#guard check "a = #4" (.array [1, "x"]) matches .ok true
#guard check "a = #4" (.map []) matches .ok false
#guard check "a = #5" (.map [(1, 2)]) matches .ok true
#guard check "a = #5" (.array []) matches .ok false
#guard checkEncoded "a = #0" "0a" matches .ok true

/-! Bare `#6` ("anything tagged with any tag number") and bare `#7` ("any
major type 7 item") are valid CDDL (Appendix C: `"#" DIGIT`): `#6` matches
any tag and `#7` any simple value or float. Both are not lowered yet, so
these assertions fail against the current resolver. -/

#guard check "a = #6" (.tag 1 (.uint 0)) matches .ok true
#guard check "a = #7" (.bool true) matches .ok true
#guard checkEncoded "a = #7" "f93c00" matches .ok true

/-! ## Tags (RFC 8610 §3.6)

`#6.n(type)` pins the tag number and constrains the content. `#6.0(tstr)` is
the prelude's `tdate` (RFC 8949 tag 0): a date-time text string. -/

#guard check "a = #6.0(tstr)" (.tag 0 "2020-01-01T00:00:00Z") matches .ok true
-- biguint (`#6.2(bstr)`, RFC 8949 tag 2) takes a byte string; a different
-- tag number, or an untagged byte string, does not match.
#guard check "a = #6.2(bstr)" (.tag 2 (.bytes [1])) matches .ok true
#guard check "a = #6.2(bstr)" (.tag 3 (.bytes [])) matches .ok false
#guard check "a = #6.2(bstr)" (.bytes []) matches .ok false
-- A content mismatch on the unassigned tag 9: the tag number is right, but
-- the expected `uint` content is a text string.
#guard check "a = #6.9(uint)" (.tag 9 "x") matches .ok false

/-! The two looser tag forms also mark a tag's item set: `#6.n` is tag
number `n` with any content (the argument of major type 6, not its encoded
additional-information width), and `#6(type)` is any tag number holding a
`type`. Neither is lowered yet, so these assertions fail against the current
resolver. -/

#guard check "a = #6.9" (.tag 9 0) matches .ok true -- unassigned tag, integer content
#guard check "a = #6(tstr)" (.tag 9 (.text "x")) matches .ok true

/-! ## Additional-information-pinned types (RFC 8610 §2.2.3)

`#mt.ai` is the data item set serialised with that major type and additional
information: `#0.0` only `0`, `#0.24` only what fits in one argument byte
(`0` and `255`, not `256`), `#1.0` only `-1`, and `#2.0`/`#3.0`/`#4.0`/
`#5.0` only the empty value of their major type. None of these are lowered
yet; each assertion below states the RFC reading and fails against the
resolver, which reports them as unsupported. -/

#guard check "a = #0.0" (.uint 0) matches .ok true
#guard check "a = #0.0" (.uint 1) matches .ok false
#guard check "a = #0.24" (.uint 0) matches .ok true
#guard check "a = #0.24" (.uint 255) matches .ok true
#guard check "a = #0.24" (.uint 256) matches .ok false
#guard check "a = #1.0" (.nint 0) matches .ok true
#guard check "a = #1.0" (.nint 1) matches .ok false
#guard check "a = #2.0" (.bytes []) matches .ok true
#guard check "a = #2.0" (.bytes [0]) matches .ok false
#guard check "a = #3.0" (.text "") matches .ok true
#guard check "a = #3.0" (.text "x") matches .ok false
#guard check "a = #4.0" (.array []) matches .ok true
#guard check "a = #4.0" (.array [0]) matches .ok false
#guard check "a = #5.0" (.map []) matches .ok true
#guard check "a = #5.0" (.map [(0, 0)]) matches .ok false

/-! A `#8` or `#9` is syntactically a DIGIT, but 8 and 9 are not among
CBOR's eight major types, so both RFC 8610 and this implementation reject
them. These are the only representation types that are errors. -/

-- The digit syntax parses; rejection is at schema resolution, not parsing.
#guard parses "a = #8" && parses "a = #9"
#guard check "a = #8" (.uint 0) matches .error _
#guard check "a = #9" (.uint 0) matches .error _

/-! ## Major type 7, the simple values (RFC 8610 §2.2.3, RFC 7049 §2.3)

`#7.20`, `#7.21`, `#7.22` and `#7.23` are the prelude's `false`, `true`,
`null` and `undefined`: they match exactly that value and no other. -/

#guard check "a = #7.20" (.bool false) matches .ok true
#guard check "a = #7.20" (.bool true) matches .ok false
#guard check "a = #7.21" (.bool true) matches .ok true
#guard check "a = #7.21" (.bool false) matches .ok false
#guard check "a = #7.22" .null matches .ok true
#guard check "a = #7.22" (.bool false) matches .ok false
#guard check "a = #7.23" .undefined matches .ok true
#guard check "a = #7.23" .null matches .ok false

/-! `#7.0` (simple value 0, `e0`) and `#7.16` (simple value 16, `f0`) are
simple values the data model does not yet hold; `#7.24` is the extended
simple values 32..255, of which `f8ff` is 255, and it excludes the value
`false` (`f4`). These assertions state the RFC reading and fail against the
current resolver and decoder. -/

#guard checkEncoded "a = #7.0" "e0" matches .ok true
#guard checkEncoded "a = #7.16" "f0" matches .ok true
#guard checkEncoded "a = #7.24" "f8ff" matches .ok true
#guard checkEncoded "a = #7.24" "f4" matches .ok false

/-! ## Floats: `#7.25` half, `#7.26` single, `#7.27` double (RFC 8610 §2.2.3)

`#7.25`, `#7.26` and `#7.27` are the *value sets* representable in half,
single and double precision, not a mandate on the wire width (RFC 8610
§2.2.3): `1.0` matches however it was encoded, so `#7.27` accepts half- and
single-encoded `1.0` too; the integer `1` matches none. `#7.25` also holds
`Infinity` and `NaN`, asserted here only for membership, never for equality
or order. These spellings are not lowered yet, so each assertion fails
against the current resolver. -/

#guard checkEncoded "a = #7.25" "f93c00" matches .ok true
#guard checkEncoded "a = #7.25" "fa3f800000" matches .ok true
#guard checkEncoded "a = #7.26" "f93c00" matches .ok true
#guard checkEncoded "a = #7.26" "fa3f800000" matches .ok true
#guard checkEncoded "a = #7.27" "fb3ff0000000000000" matches .ok true
#guard checkEncoded "a = #7.27" "f93c00" matches .ok true
#guard checkEncoded "a = #7.27" "fa3f800000" matches .ok true
#guard checkEncoded "a = #7.25" "f97c00" matches .ok true
#guard checkEncoded "a = #7.25" "f97e00" matches .ok true
#guard checkEncoded "a = #7.25" "01" matches .ok false

end Rfc8610Representation
