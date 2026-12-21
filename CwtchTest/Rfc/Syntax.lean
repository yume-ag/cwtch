import CwtchTest.Rfc.Util

/-!
# Syntax: the grammar and its lexical rules

The grammar of Appendix B and the lexical rules of §3.1, as updated by RFC 9682
(string escapes; files with no rules). Appendix E (JSON) and Appendix G (EDN)
describe other front ends: their syntax is checked to be *rejected* as CDDL.
-/

open Cwtch Rfc

namespace Rfc.Syntax

/-! ## Files, comments and whitespace

`cddl = S 1*(rule S)` (Appendix B) needs at least one rule, `S` is only
spaces, LF, CRLF and `;`-comments, and a comment ends only at an LF or CRLF
(`COMMENT = ";" *PCHAR CRLF`). -/

-- An empty file has no rule (RFC 8610, App B `cddl`).
#guard parses "" == false
-- A file holding only a comment has no rule either.
#guard parses "; just a comment\n" == false
-- `COMMENT = ";" *PCHAR CRLF`: a `;` with no LF/CRLF after it is no comment.
#guard parses "a = 1; no newline" == false
-- An LF-terminated comment after a rule is fine.
#guard parses "a = 1\n; c\n" == true
-- So is a CRLF-terminated one (`CRLF = %x0A / %x0D.0A`).
#guard parses "a = 1\r\n; c\r\n" == true
-- `WS = SP / NL` has no TAB; a tab between tokens is not valid `S`.
#guard parses "a\t=\t1" == false
-- A bare CR is only valid as the first half of `CRLF`, never on its own.
#guard parses "a = 1\rb = 2" == false

/-! ## Names

`id = EALPHA *(*("-" / ".") (EALPHA / DIGIT))`, `EALPHA = ALPHA / "@" /
"_" / "$"` (Appendix B).  From §3.1: a name may start with `@`, `_` or `$`,
may contain hyphens, dots and several separators in a row and end in a
digit; it may not start with a digit, hyphen or dot, nor end in one.
Names are case sensitive (§3.1). -/

-- Leading `@`, `_` and `$`, internal `-`/`.` (including runs), trailing digit.
#guard parses "@x = 1" && parses "_x = 2" && parses "$x = 3" &&
  parses "a-b.c9 = 4" && parses "a--b = 5" && parses "x..y = 6" && parses "foo9 = 7"

-- A name may not start with a digit.
#guard parses "1x = 1" == false
-- …nor with a hyphen or a dot.
#guard parses "-x = 1" == false
#guard parses ".x = 1" == false
-- …nor end in a hyphen or a dot.
#guard parses "x- = 1" == false
#guard parses "x. = 1" == false

-- Names are case sensitive: one root referencing `a` and `A` settles both
-- orders, which a case-folding resolver could not.
#guard check "root = [a, A]\na = 1\nA = 2" (.array [1, 2]) matches .ok true
#guard check "root = [a, A]\na = 1\nA = 2" (.array [2, 1]) matches .ok false

-- In expression position `min..max` is *one* name; the range operator needs
-- surrounding spaces.
#guard fmt "a = min..max" == "a = min..max\n"
#guard fmt "a = min .. max" == "a = min .. max\n"

/-! ## Numbers

`uint = DIGIT1 *DIGIT / "0x" 1*HEXDIG / "0b" 1*BINDIG / "0"`,
`int = ["-"] uint`, and `number = hexfloat / (int ["." fraction]
["e" exponent])` (Appendix B).  ABNF strings such as `"0x"` and `"0b"` are
case insensitive, and so are the `e`/`p` exponent markers (§3.1). -/

-- Decimal recursion of the ABNF for `uint` puts a lone `0` last, so `01` is
-- not a number: a decimal uint starts with a nonzero digit, or is `0`.
#guard parses "a = 01" == false

-- Exact integer values, in each radix and negative.
#guard check "a = 0x1F" (.uint 31) matches .ok true
#guard check "a = 0b101" (.uint 5) matches .ok true
#guard check "a = -2" (CBOR.ofInt (-2)) matches .ok true
-- Hex digits may be either case.
#guard check "a = 0xab" (.uint 171) matches .ok true
-- …as are the `0x` and `0b` prefixes themselves (ABNF quoted strings).
#guard parses "a = 0X1F" == true
#guard parses "a = 0B10" == true

-- `fraction = 1*DIGIT` and `exponent = ["+"/"-"] 1*DIGIT`: no bare `.`, no
-- bare `e`, no leading-dot fraction, and `0o…` is EDN octal, not CDDL.
#guard !parses "a = .5" && !parses "a = 1." && !parses "a = 1e"
#guard parses "a = 0o77" == false

-- A hexfloat needs `p` followed by an exponent; `0x1.8p` has no exponent
-- digits (`hexfloat = ["-"] "0x" 1*HEXDIG ["." 1*HEXDIG] "p" exponent`).
#guard parses "a = 0x1.8p" == false

-- Valid exponent signs and case variants parse (float semantics are checked
-- in `Values`); here only the spelling is recognised.
#guard parses "a = 1e+3" == true

#guard parses "a = 0x1.8P0" == true

/-! ## Text strings

Text strings follow RFC 8259 §7 (§3.1): JSON escapes, `\uXXXX` with
surrogate pairs, and no Unicode normalization (§3.1).  `SCHAR` (Appendix B)
excludes the C0 controls and DEL from the unescaped characters. -/

-- A JSON escape decodes to its byte value.
#guard check "a = \"\\n\"" (.text "\n") matches .ok true
-- A surrogate pair decodes to the code point between the two halves.
#guard check "a = \"\\uD83D\\uDE00\"" (.text "😀") matches .ok true
-- `\q` is not a JSON escape.
#guard parses "a = \"\\q\"" == false

-- A raw C0 control (TAB) and a raw DEL are not allowed unescaped.
#guard parses "a = \"\t\"" == false
#guard parses ("a = \"" ++ String.ofList [Char.ofNat 0x7F] ++ "\"") == false

-- Processing does not involve normalization: the composed form built by
-- `\u00E9` is not the decomposed `e` + U+0301.
#guard check "a = \"\\u00E9\"" (.text (String.ofList ['e', Char.ofNat 0x301]))
  matches .ok false

/-! ## Byte strings

`bytes = [bsqual] %x27 *BCHAR %x27`, `bsqual = "h" / "b64"`, `BCHAR` ends in
`/ SESC / CRLF` (Appendix B).  The prefix is case insensitive, prefixed
strings ignore whitespace and `;`-comments, and unprefixed strings are
text-like (§3.1) but may contain a literal LF/CRLF and keep `;` and space
literally. -/

-- Base64 with padding, and both the standard (`+`, `/`) and URL (`-`, `_`)
-- alphabets decode to the same bytes, each a full quartet.
#guard check "a = b64'Zm8='" (.bytes [0x66, 0x6f]) matches .ok true
#guard check "a = b64'+/8A'" (.bytes [0xfb, 0xff, 0x00]) matches .ok true
#guard check "a = b64'-_8A'" (.bytes [0xfb, 0xff, 0x00]) matches .ok true

-- The `h`/`b64` prefix is case insensitive, as ABNF quoted strings are.
#guard check "a = H'68'" (.bytes [0x68]) matches .ok true
#guard check "a = B64'aGk='" (.bytes [0x68, 0x69]) matches .ok true

-- Whitespace *and* a `;`-comment are ignored inside a prefixed string (§3.1).
#guard check "a = h'68 ; hi\n69'" (.bytes [0x68, 0x69]) matches .ok true

-- Unprefixed strings use JSON escapes: `\n` and `\uXXXX` decode to their
-- bytes, not to the bare characters after the backslash.
#guard check "a = '\\n'" (.bytes [0x0a]) matches .ok true
#guard check "a = '\\u0041'" (.bytes [0x41]) matches .ok true

-- `\'` is allowed, and space and `;` stay literal (no comment is started
-- inside a byte string).
#guard check "a = 'it\\'s; ok'" (.bytes "it's; ok".toUTF8.toList) matches .ok true

-- `BCHAR` includes `CRLF`, so a literal newline is part of the bytes.
#guard check "a = 'a\nb'" (.bytes [0x61, 0x0a, 0x62]) matches .ok true

-- Byte strings in all three spellings.
#guard check "a = h'6869'" (.bytes [0x68, 0x69]) matches .ok true
#guard check "a = 'hi'" (.bytes [0x68, 0x69]) matches .ok true
#guard check "a = b64'aGk'" (.bytes [0x68, 0x69]) matches .ok true
#guard check "a = b64'aGVsbG8'" (.bytes "hello".toUTF8.toList) matches .ok true
#guard check "a = b64'aGVsbG8h'" (.bytes "hello!".toUTF8.toList) matches .ok true
#guard check "a = b64'aGVs bG8_'" (.bytes [0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x3f]) matches .ok true

-- Base16 needs pairs of hex digits; a broken base64 is no base64; `b32` and
-- `h32` prefixes are EDN (Appendix G.2), not CDDL.
#guard (problems "a = b64'@@@@'").isEmpty == false
#guard parses "a = b32'aa'" == false
#guard parses "a = h32'72'" == false

/-! ## Appendix B corners, and what is *not* CDDL

`optcom = S ["," S]` (a trailing comma is decoration); `genericarg = "<" S
type1 S *("," S type1 S ) ">"` (arguments are `type1`, so a choice must be
parenthesized); and `type1 = type2 [S (rangeop / ctlop) S type2]` (a type1
carries at most one control, so chained controls need parentheses). -/

-- The comma is optional, including in the final entry.
#guard parses "a = [1, 2,]" == true

-- A generic argument is a `type1`, so `1 / 2` must be parenthesized.
#guard parses "a = f<1 / 2, 3>" == false
#guard parses "a = f<(1 / 2), 3>" == true

-- One control per `type1`; chaining needs parentheses.
#guard parses "a = uint .ge 0 .le 10" == false
#guard parses "a = (uint .ge 0) .le 10" == true

-- A type in nested parentheses is still a type: `((t))` is `(t)` in
-- parentheses, also as a key or a choice (`type2 = "(" S type S ")"`).
#guard check "a = ((int)) / tstr" 1 matches .ok true
#guard check "a = [((int)) / tstr]" (.array ["x"]) matches .ok true
#guard check "a = {((int)) => tstr}" (.map [(1, "x")]) matches .ok true
#guard check "a = {((int)) => tstr}" (.map [("y", "x")]) matches .ok false
#guard check "a = (((uint)))" 1 matches .ok true
-- Nested parentheses around a group of two are still a group.
#guard check "a = [((uint, tstr))]" (.array [1, "x"]) matches .ok true

-- EDN-only syntax (Appendix G) is not CDDL: embedded CBOR, string
-- concatenation and slash comments are all rejected.
#guard parses "a = <<1>>" == false
#guard parses "a = \"x\" \"y\"" == false
#guard parses "a = [/c/ 1]" == false

end Rfc.Syntax

namespace Rfc.Syntax

/-! ## What the lexical errors say -/

def parseError (s : String) : String :=
  match Parse.parseFile s with
  | .ok _ => "parses"
  | .error e => s!"{e.pos.line}:{e.pos.col}: {e.msg}"

#guard parseError "a\t= 1" == "1:2: a tab isn't whitespace in CDDL (RFC 8610, Appendix B); use spaces"
#guard parseError "a = 1\rb = 2" == "1:6: a carriage return must be followed by a line feed (RFC 8610, Appendix B)"
#guard parseError "a = 1 ; end" == "1:7: a comment must end with a newline (RFC 8610, Appendix B)"
#guard parseError "a = 007" == "1:5: a number can't start with 0, unless it is 0 (RFC 8610, Appendix B)"
#guard parseError "" == "1:1: a CDDL file needs at least one rule (RFC 8610, Appendix B)"
-- CRLF line ends are fine, in comments too.
#guard parses "; first\r\na = 1 ; one\r\nb = 2\r\n"
#guard fmt "; c\r\na = 1\r\n" == "; c\na = 1\n"
-- `0` and `0.5` are numbers; a hex float with an exponent is fine.
#guard parses "a = 0  b = 0.5  c = 0x1.8p1  d = -0"
-- JSON escapes in an unprefixed byte string, and a surrogate pair.
#guard check "a = '\\ud83d\\ude00'" (.bytes [0xf0, 0x9f, 0x98, 0x80]) matches .ok true
-- A comment in a base64 byte string.
#guard check "a = b64'aG ; the h\nk='" (.bytes [0x68, 0x69]) matches .ok true

end Rfc.Syntax
