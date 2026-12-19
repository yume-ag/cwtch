# 1. Reading CDDL files through a separate syntax tree

Date: 2026-12-19

## Status

Accepted. The two front ends it mentions under Consequences are merged by ADR 0002.

## Context

Until now, CDDL could only be written inside Lean, as `cddl` blocks parsed by
Lean's own parser through syntax categories. That approach can't read
ordinary `.cddl` files: names such as `kes-period` and `$hash32` aren't Lean
identifiers, entries don't need commas, sockets (`/=`, `//=`) are common, and
real files use constructs the core AST can't express yet (`.cbor`, floats,
unwrapping). Real files need to be read at run time, by a command-line tool,
as well as at compile time.

## Decision

* **Two levels of syntax.** `Cwytch.Surface` is a syntax tree for the whole
  RFC 8610 grammar, with positions and comments. `Cwytch.Resolve` lowers it to
  the core AST of `Cwytch.Ast`, which is what the semantics, validator and
  proofs are about. The core stays small; anything the core can't express is
  reported as "not supported yet", with its position, instead of failing the
  parse.
* **A hand-written parser over UTF-8 bytes** (`Cwytch.Parse`), with a small
  Parsec-style monad of its own, rather than Lean's parser or
  `Std.Internal.Parsec`. Lean's parser can't run outside the elaborator, which
  rules it out for the executable, and `Std.Internal` is not a stable API.
* **Each rule is resolved on its own.** A schema can be built from any rule
  whose dependencies all resolve, so one unsupported rule doesn't make a large
  schema such as Conway's unusable.
* **The prelude is inlined.** Prelude names become core types where they are
  used, rather than rules added to every schema, so schemas loaded from
  different files never have clashing prelude rules.
* **`cddl_file` reuses the `cddl` machinery.** It defines a Lean constant per
  rule and records it in the same environment extension, so `cddl_schema` and
  `cddl` blocks work with rules from files.
* **The executable doesn't import `Lean`**, and parses its own arguments,
  so it has no dependencies beyond the Lean core library.
* **`bytesLit` joins the core**, since byte string literals are common in real
  schemas and cost one constructor and one proof case.

## Consequences

* There are now two front ends: `cddl` blocks (Lean's parser, straight to the
  core) and files (this parser, through the syntax tree). They accept
  different languages: blocks have no sockets or non-identifier names. Moving
  blocks onto the syntax tree and resolver would remove the duplication, at
  the cost of rewriting `Cwytch.Syntax`.
* The parser and resolver are unverified code in front of a verified
  validator. Soundness is relative to the core schema they produce.
* The CBOR decoder is also unverified. (Later: a round trip with an
  encoder is proved; see `Cwytch/CBOR/RoundTrip.lean`.)
* Comments survive formatting only before and after rules and group entries.
