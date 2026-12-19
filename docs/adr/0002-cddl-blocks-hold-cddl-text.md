# 2. `cddl` blocks hold CDDL text

Date: 2026-12-19

## Status

Accepted. Resolves the "two front ends" consequence of ADR 0001.

## Context

After ADR 0001 there were two front ends. `cddl` blocks were parsed by
Lean's own parser, through syntax categories, and elaborated straight to the
core. `.cddl` files went through `Cwytch.Parse` and `Cwytch.Resolve`. The two
accepted different languages: Lean tokens can't express names such as
`kes-period` or `$hash32`, blocks needed commas between entries, and sockets
were only available in files. Each fix to the language had to be made
twice.

## Decision

* **The body of a block is raw text.** A small custom parser takes every
  line after `cddl N where` up to the first line that starts in column 0
  (other than a `;` comment) as one atom. `Cwytch.Parse` reads it, with the
  text padded so that its lines and columns are the Lean file's, and errors
  point at the offending token.
* **One elaboration path.** `Cwytch.Syntax.Elab.defineRules` serves both
  blocks and `cddl_file`: it resolves names that aren't among the rules
  through Lean's name resolution (namespaces, `open`, `Extra.set`), passes
  the CDDL rules it finds to the resolver as external rules, defines a
  constant per rule, and builds the schema.
* **Blocks are strict, files lenient.** In a block, what the core can't
  express yet is an error. In a file it is a warning and the rules involved
  are left out, so a large third-party schema stays usable.

## Consequences

* Blocks and files accept the same language, and changes to it are made
  once. The Lean syntax categories for CDDL are gone.
* Rules in blocks must be indented, and Lean `--` comments can't be used
  inside a block (CDDL `;` comments can; one just before a rule becomes its
  docstring).
* A `.cddl` file read by `cddl_file` can refer to rules Lean knows about,
  by their Lean names.
* Lean's editor support for the block body is what `defineRules` adds:
  hover and go-to-definition on names that refer to rules, and declaration
  ranges on rules. There is no syntax highlighting inside the body.
* Messages that point at another definition give its line only, since Lean
  counts columns from 0 and cwytch from 1.
