# 7. Unicode tables are generated from the Unicode Character Database

Date: 2026-12-20

## Status

Accepted

## Context

`.regexp` patterns are XSD regular expressions (RFC 8610 §3.8.3), whose
`\p{…}`, `\d` and `\w` are defined by Unicode general categories and blocks.
Lean's standard library doesn't have them, and approximating them (`\d` as
ASCII digits) gets non-ASCII text wrong.

## Decision

`scripts/GenUnicode.lean` reads `extracted/DerivedGeneralCategory.txt` and
`Blocks.txt` from the Unicode Character Database and writes
`Cwytch/Unicode.lean`, which is checked in. The dev shell provides the
database as `UNICODE_DATA` from nixpkgs, so the flake lock pins the Unicode
version (17.0.0 at first); regenerate after updating the lock:

    nix develop -c sh -c \
      'lake env lean --run scripts/GenUnicode.lean "$UNICODE_DATA" > Cwytch/Unicode.lean'

The categories are kept as runs of code points in a string literal, decoded
once into an array and searched by a binary search on fuel, so the kernel can
still evaluate `.regexp`. `\i` and `\c` use the name characters of XML 1.0
(fifth edition), which XSD 1.1 allows, rather than XSD 1.0's tables from an
older Unicode.

## Consequences

* `\p{Lu}`, `\p{L}`, `\p{IsBasicLatin}`, `\d`, `\w` and class subtraction
  follow XSD over all of Unicode.
* Which characters match can change when the lock moves to a newer Unicode
  (new characters are assigned categories), which is what Unicode intends.
* The generated file is about 40 KB; building does not need the database.
