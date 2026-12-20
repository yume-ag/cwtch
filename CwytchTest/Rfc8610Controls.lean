import Cwytch

/-!
# RFC 8610 §3.8 controls: `.size`, `.bits`, `.regexp`, `.cbor`, `.cborseq`,
`.and` and `.within`

Bounded conformance checks for the control operators, on the edges the other
test files don't touch yet. Every guard states what RFC 8610 says; a guard
that fails marks where the implementation still differs from the RFC
(e.g. an operator that is reported "not supported yet" or an approximation
such as an ASCII-only `\d`). `.ok false` always means the schema *resolved*
and rejected the data, never an unsupported-operator error.
-/

open Cwytch

namespace Rfc8610Controls

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-! ## `.size` (RFC 8610 §3.8.1)

`uint .size N` is `0 ... 256**N`, a bound on the value, not on its wire
representation. -/

-- `uint .size 3`: 16777215 = 2**24 - 1 needs three bytes.
#guard check "a = uint .size 3" 16777215 matches .ok true
-- `uint .size 3`: 16777216 = 2**24 needs four.
#guard check "a = uint .size 3" 16777216 matches .ok false

-- A text string's size is its UTF-8 byte length, so a range of sizes can
-- pin a multi-byte character: `é` is two bytes.
#guard check "a = tstr .size (1 .. 2)" "é" matches .ok true
#guard check "a = tstr .size (1 ... 2)" "é" matches .ok false

/-! ## `.bits` (RFC 8610 §3.8.2)

Bit `n` of a byte string is `str[n >> 3] & (1 << (n & 7))`; of a uint, bit
`n` of its value. The control names the bit numbers allowed. -/

-- `0 / 8`: only the low bit of the first byte, and the low bit of the
-- second, may be set. The first byte has one positive and one negative case.
#guard check "a = bstr .bits (0 / 8)" (.bytes [0x01]) matches .ok true
#guard check "a = bstr .bits (0 / 8)" (.bytes [0x02]) matches .ok false

-- `.bits 8` names bit 8 alone: it is the low bit of the second byte, not a
-- repeated first-byte mask, so `[0x00, 0x01]` is set and `[0x01, 0x00]` isn't.
#guard check "a = bstr .bits 8" (.bytes [0x00, 0x01]) matches .ok true
#guard check "a = bstr .bits 8" (.bytes [0x01, 0x00]) matches .ok false

-- No bits set is always fine, so an all-clear value need not be the same
-- length as the flag word that named the bits.
#guard check "a = bstr .bits (0 / 8)" (.bytes []) matches .ok true
#guard check "a = bstr .bits (0 / 8)" (.bytes [0x00]) matches .ok true
#guard check "a = bstr .bits (0 / 8)" (.bytes [0x00, 0x00, 0x00]) matches .ok true

-- The classic `rwx = &(r: 2, w: 1, x: 0)`: bits 0..2 only; 0 and 3 are fine.
#guard check "a = uint .bits rwx  rwx = &(r: 2, w: 1, x: 0)" 0 matches .ok true
#guard check "a = uint .bits rwx  rwx = &(r: 2, w: 1, x: 0)" 3 matches .ok true

-- Non-contiguous allowed bits: `rx = &(r: 2, x: 0)` leaves bit 1 out, so 5
-- (bits 0 and 2) fits and 2 (bit 1) does not.
#guard check "a = uint .bits rx  rx = &(r: 2, x: 0)" 5 matches .ok true
#guard check "a = uint .bits rx  rx = &(r: 2, x: 0)" 2 matches .ok false

/-! ## `.regexp` (RFC 8610 §3.8.3)

An XSD regular expression, matched against the whole string. -/

-- The RFC 8610 running example; `\\.` in CDDL is `\.` for XSD.
#guard check "a = tstr .regexp \"[A-Za-z0-9]+@[A-Za-z0-9]+(\\\\.[A-Za-z0-9]+)+\""
    "N1@CH57HF.4Znqe0.dYJRN.igjf" matches .ok true
#guard check "a = tstr .regexp \"[A-Za-z0-9]+@[A-Za-z0-9]+(\\\\.[A-Za-z0-9]+)+\""
    "N1@CH57HF-x4Znqe0.dYJRN.igjf" matches .ok false

-- XSD patterns are anchored: a trailing character doesn't match.
#guard check "a = tstr .regexp \"abc\"" "abc!" matches .ok false

-- XSD has no case-insensitive flag; `[a-z]` is exactly the lowercase.
#guard check "a = tstr .regexp \"[a-z]+\"" "ABC" matches .ok false
#guard check "a = tstr .regexp \"[a-z]+\"" "abc" matches .ok true

-- Character class subtraction: letters but not vowels.
#guard check "a = tstr .regexp \"[a-z-[aeiou]]\"" "b" matches .ok true
#guard check "a = tstr .regexp \"[a-z-[aeiou]]\"" "a" matches .ok false

-- `\d` is all Unicode digits, including the Arabic-Indic digit zero.
#guard check "a = tstr .regexp \"\\\\d\"" "٠" matches .ok true
#guard check "a = tstr .regexp \"\\\\d\"" "5" matches .ok true

-- `.` matches any character but `\r` or `\n`.
#guard check "a = tstr .regexp \".\"" "x" matches .ok true
#guard check "a = tstr .regexp \".\"" "\n" matches .ok false
#guard check "a = tstr .regexp \".\"" "\r" matches .ok false

-- CDDL unescapes the string before XSD sees it, so `\u0041` is `A`.
#guard check "a = tstr .regexp \"\\u0041\"" "A" matches .ok true

/-! ## `.cbor` and `.cborseq` (RFC 8610 §3.8.4) -/

-- `.cbor` needs one encoded item, so empty bytes match nothing.
#guard check "a = bytes .cbor uint" (.bytes []) matches .ok false

-- `.cborseq` reads a sequence of items, taken as an array: empty matches
-- an empty array type, and exactly two items match `[uint, uint]`.
#guard check "a = bytes .cborseq []" (.bytes []) matches .ok true
#guard check "a = bytes .cborseq [uint, uint]" (.bytes (CBOR.encode 1 ++ CBOR.encode 2)) matches .ok true

-- Malformed payloads: a truncated item, a lone break, a valid item with a
-- trailing break, and a reserved additional-information value.
#guard check "a = bytes .cborseq [uint]" (.bytes [0x18]) matches .ok false
#guard check "a = bytes .cborseq [* uint]" (.bytes [0xff]) matches .ok false
#guard check "a = bytes .cborseq [uint]" (.bytes [0x01, 0xff]) matches .ok false
#guard check "a = bytes .cborseq [uint]" (.bytes [0x1e]) matches .ok false

/-! ## `.and` and `.within` (RFC 8610 §3.8.5)

Both mean the intersection; they only differ in intent. -/

#guard check "a = (0 .. 100) .and (50 .. 150)" 50 matches .ok true
-- 25 is in only the left operand; 125 is in only the right.
#guard check "a = (0 .. 100) .and (50 .. 150)" 25 matches .ok false
#guard check "a = (0 .. 100) .and (50 .. 150)" 125 matches .ok false
#guard check "a = (0 .. 100) .and (50 .. 150)" "x" matches .ok false
-- `.within` additionally intends a subset: 125 is right-only, so the
-- left operand cannot be dropped. The schema is a valid subset relationship.
#guard check "a = (50 .. 100) .within (0 .. 150)" 50 matches .ok true
#guard check "a = (50 .. 100) .within (0 .. 150)" 125 matches .ok false
#guard check "a = (50 .. 100) .within (0 .. 150)" "x" matches .ok false

end Rfc8610Controls
