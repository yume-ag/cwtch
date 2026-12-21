import CwtchTest.Rfc.Util

/-!
# Control operators: .size, .bits, .regexp, .cbor, .cborseq, .and, .within

§3.8.1 to §3.8.5. The comparison controls are in `Compare`.
-/

open Cwtch Rfc

namespace Rfc.Controls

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

/-! ## `.size` counts UTF-8 bytes (RFC 8610 §3.8.1)

A text string's size is its length in UTF-8 bytes, so `"é"` is two. -/

#guard check "a = tstr .size 2" "é" matches .ok true
#guard check "a = tstr .size 1" "é" matches .ok false

-- `.size` (RFC 8610 §3.8.1): exactly `n` bytes for strings...
#guard check "a = bstr .size 2" (.bytes [1, 2]) matches .ok true
#guard check "a = bstr .size 2" (.bytes [1]) matches .ok false
#guard check "a = bstr .size 2" (.bytes [1, 2, 3]) matches .ok false
#guard check "a = tstr .size n  n = 3" "abc" matches .ok true
#guard check "a = tstr .size n  n = 3" "ab" matches .ok false
#guard check "a = bstr .size (1 .. 2)" (.bytes [1]) matches .ok true
#guard check "a = bstr .size (1 .. 2)" (.bytes []) matches .ok false
#guard check "a = bstr .size (1 ... 3)" (.bytes [1, 2, 3]) matches .ok false
-- ...and at most `n` bytes for a `uint`: `uint .size 1` is `0 ... 256`.
#guard check "a = uint .size 1" 0 matches .ok true
#guard check "a = uint .size 1" 255 matches .ok true
#guard check "a = uint .size 1" 256 matches .ok false
#guard check "a = uint .size 0" 0 matches .ok true
#guard check "a = uint .size 0" 1 matches .ok false
-- With a range, a `uint` may fit in any size in it, so the upper bound counts.
#guard check "a = uint .size (2 .. 3)" 1 matches .ok true
#guard check "a = uint .size (2 .. 3)" 16777216 matches .ok false

/-! ## `.size` (RFC 8610 §3.8.1)

The controller is a type, so `(1 / 3)` names two allowed sizes; a
`0 ... 0` range is empty (the upper bound is excluded), and the target is
only a byte/text string or uint (§3.8.1). -/

-- A choice controller: lengths 1 and 3 match, 2 does not.
#guard check "a = bstr .size (1 / 3)" (.bytes [0x01]) matches .ok true
#guard check "a = bstr .size (1 / 3)" (.bytes [0x01, 0x02, 0x03]) matches .ok true
#guard check "a = bstr .size (1 / 3)" (.bytes [0x01, 0x02]) matches .ok false
-- An exclusive `0 ... 0` is empty, so even the empty byte string is rejected
-- (no Nat-underflow reading that would turn it into `.size 0`).
#guard check "a = bstr .size (0 ... 0)" (.bytes []) matches .ok false
-- A choice of a size and a range, and the name of an integer rule.
#guard check "a = tstr .size (1 / 4 .. 5)" "abcd" matches .ok true
#guard check "a = tstr .size (1 / 4 .. 5)" "ab" matches .ok false
#guard check "a = bstr .size (n / 1)  n = 2" (.bytes [1, 2]) matches .ok true
-- A target that is a choice is fine if some of it can be sized: `int` is
-- `uint / nint`.
#guard check "a = int .size 1" 255 matches .ok true
#guard problems "a = int .size 1" == []
#guard problems "a = [uint] .size 1" == ["1:13: error: .size is only defined for text strings, byte strings and unsigned integers"]

-- `.size` is not defined for nint, array or map targets: those are invalid
-- schemas (a resolution error), not schemas that match nothing.
#guard check "a = nint .size 1" (.nint 0) matches .error _
#guard check "a = [uint] .size 1" (.array [1]) matches .error _
#guard check "a = {x: uint} .size 1" (.map [("x", 1)]) matches .error _
-- The three previous errors are schema-level, not parse failures: all three
-- target spellings are valid CDDL syntax.
#guard parses "a = nint .size 1" && parses "a = [uint] .size 1" &&
  parses "a = {x: uint} .size 1"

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
-- `{n,m}`: the optional copies are nested, `(a(a)?)?`, and match as `a?a?` does.
#guard check "a = tstr .regexp \"a{1,3}\"" "" matches .ok false
#guard check "a = tstr .regexp \"a{1,3}\"" "aaa" matches .ok true
#guard check "a = tstr .regexp \"a{1,3}\"" "aaaa" matches .ok false
#guard check "a = tstr .regexp \"(ab|a){0,2}b\"" "aabb" matches .ok true
#guard check "a = tstr .regexp \"(a?){0,3}b\"" "aab" matches .ok true
#guard check "a = [* tstr .regexp \"[a-z]{0,200}\"]" (.array ["abc", "", "x"]) matches .ok true

/-! ## `.regexp`: patterns too large, and errors

A pattern compiles to at most `Regex.maxStates` NFA states. Nested repetitions
multiply: `(a{1000}){1000}` would need a million, so it is not supported. -/

#guard problems "a = tstr .regexp \"(a{1000}){1000}\"" ==
  ["1:18: not supported yet: .regexp with a pattern that compiles to 1000001 states, more than 10000"]
-- 9999 states and the accepting one: just within the limit.
#guard (Regex.parse "(a{909}){11}").isOk
#guard Regex.parse "(a{1000}){10}" matches .error { unsupported := true, .. }
#guard Regex.parse "a{1001}" matches
  .error { msg := "a repetition count above 1000", unsupported := true }
#guard Regex.parse "a{" matches .error { msg := "expected a number in {…}", unsupported := false }
#guard problems "a = tstr .regexp \"a{1001}\"" ==
  ["1:18: not supported yet: .regexp with a repetition count above 1000"]

/-! ## `.regexp` is XSD (RFC 8610 §3.8.3)

XSD regular expressions have no `^`/`$` anchors: they are ordinary characters
(matching the whole string is implicit), and `\w` is every character except
Unicode punctuation, separators, and Other — so connector punctuation is *not*
a word character, but symbols and letters such as `é` are. -/

#guard check "a = tstr .regexp \"^a$\"" "^a$" matches .ok true
#guard check "a = tstr .regexp \"^a$\"" "a" matches .ok false
#guard check "a = tstr .regexp \"\\\\w\"" "é" matches .ok true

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

-- `.cbor`: a byte string holding an encoded item (RFC 8610 §3.8.4).
#guard check "a = bytes .cbor uint" (.bytes [0x18, 0x64]) matches .ok true
#guard check "a = bytes .cbor uint" (.bytes [0x61, 0x61]) matches .ok false
#guard check "a = bytes .cbor uint" (.bytes [0xff]) matches .ok false
#guard check "a = bytes .cbor uint" (.bytes [0x01, 0x02]) matches .ok false
#guard check "a = bytes .cbor uint" (.text "x") matches .ok false
#guard check "a = #6.24(bytes .cbor [uint, tstr])"
  (.tag 24 (.bytes (CBOR.encode (.array [1, "x"])))) matches .ok true
-- The byte string must also match the type `.cbor` is applied to.
#guard check "a = two .cbor uint  two = bytes .size 2" (.bytes [0x18, 0x64]) matches .ok true
#guard check "a = two .cbor uint  two = bytes .size 2" (.bytes [0x01]) matches .ok false
-- `.cborseq`: a sequence of items, matched as an array.
#guard check "a = bytes .cborseq [uint, tstr]" (.bytes (CBOR.encode 1 ++ CBOR.encode "x")) matches .ok true
#guard check "a = bytes .cborseq [uint, tstr]" (.bytes (CBOR.encode 1)) matches .ok false
#guard check "a = bytes .cborseq [* uint]" (.bytes []) matches .ok true

-- `.cborseq` needs a byte-string target (§3.8.4).
#guard check "a = tstr .cborseq [uint]" "x" matches .error _
#guard problems "a = uint .cbor any" == ["1:11: error: .cbor is only defined for byte strings"]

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

end Rfc.Controls

namespace Rfc.Controls

/-! ## Unicode in `.regexp` (XSD Appendix F) -/

#guard check "a = tstr .regexp \"\\\\p{Lu}\\\\p{Ll}*\"" "Émile" matches .ok true
#guard check "a = tstr .regexp \"\\\\p{Lu}\\\\p{Ll}*\"" "émile" matches .ok false
#guard check "a = tstr .regexp \"\\\\P{L}+\"" "12 !" matches .ok true
#guard check "a = tstr .regexp \"\\\\p{IsGreekandCoptic}+\"" "αβγ" matches .ok true
#guard check "a = tstr .regexp \"\\\\w+\"" "été" matches .ok true
#guard check "a = tstr .regexp \"\\\\w\"" "«" matches .ok false
#guard check "a = tstr .regexp \"\\\\i\\\\c*\"" "_x-1" matches .ok true
#guard check "a = tstr .regexp \"\\\\i\\\\c*\"" "1x" matches .ok false
-- A negated class with a subtraction, and a negated escape inside a class.
#guard check "a = tstr .regexp \"[^a-z-[x]]\"" "x" matches .ok false
#guard check "a = tstr .regexp \"[^a-z-[x]]\"" "A" matches .ok true
#guard check "a = tstr .regexp \"[\\\\d-[0]]\"" "٣" matches .ok true
#guard check "a = tstr .regexp \"[\\\\P{L}a]\"" "a" matches .ok true
#guard problems "a = tstr .regexp \"\\\\p{Xx}\"" ==
  ["1:18: error: this is not a regular expression .regexp accepts: unknown Unicode category or block \\p{Xx}"]
#guard problems "a = tstr .regexp \"[a-c-[b]x]\"" ==
  ["1:18: error: this is not a regular expression .regexp accepts: a class subtraction must come last in the class"]

end Rfc.Controls

namespace Rfc.Controls

-- Targets that can't be what a control needs, built from tags and simple values.
#guard problems "a = #6(any) .lt 5" == ["1:14: error: .lt is only defined for numbers"]
#guard problems "a = #7.1 .size 1" ==
  ["1:11: error: .size is only defined for text strings, byte strings and unsigned integers"]
-- A number compared with .eq can be any kind of number, so it may be a target.
#guard problems "a = (int .eq 1) .lt 5" == []
#guard problems "a = (uint .and tstr) .size 1" ==
  ["1:23: error: .size is only defined for text strings, byte strings and unsigned integers"]

end Rfc.Controls
