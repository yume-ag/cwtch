# 8. The lexical rules of Appendix B are followed strictly

Date: 2026-12-20

## Status

Accepted

## Context

RFC 8610's ABNF (Appendix B, as updated by RFC 9682) is stricter than many
CDDL tools are about a few things that turn up in hand-written files:

* `WS = SP / NL`, so a tab is not whitespace;
* `CRLF = %x0A / %x0D.0A`, so a carriage return on its own is not a line end;
* `COMMENT = ";" *PCHAR CRLF`, so a file can't end in a comment without a
  newline, and a comment can't hold a control character (a tab included);
* `SCHAR`, `BCHAR` and `PCHAR` leave out C0 and C1 controls and DEL;
* a decimal `uint` has no leading zeros, and a hex float needs its `p`
  exponent.

The conformance tests in `CwytchTest/Rfc/Syntax.lean` expect the strict
reading. Accepting more would let files through that other tools that follow
the ABNF reject.

## Decision

Follow the ABNF. Each case is a parse error with a message that says what to
change (for a tab: use spaces). Where RFC 9682 relaxed the grammar, follow it:
`H'…'` and `B64'…'` prefixes are case-insensitive, as are `0X` and `0B`, and
the escapes of unprefixed byte strings are JSON's. A file with no rule is an
error too: RFC 9682 §3.1 makes that a semantic constraint, checked after
directives, but there are no directives here, so it is checked when parsing.

## Consequences

* A file with tabs, bare CRs, or a final comment without a newline has to be
  fixed before it can be used; the message says how.
* Relaxing any of these later (for example, a lenient mode for tabs) only
  needs a change in `Cwytch/Parse.lean` and the tests that pin it.
