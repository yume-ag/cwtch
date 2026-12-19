# cwytch

CDDL ([RFC 8610](https://www.rfc-editor.org/rfc/rfc8610)) in Lean 4: a
formal meaning for schemas, a validator proved sound against that meaning,
and CDDL notation embedded in Lean source.

This is an early spike that explores what a Lean take on
[cuddle](https://github.com/IntersectMBO/cuddle) could offer. It covers a core
fragment of CDDL, not the whole language.

```lean
import Cwytch
open Cwytch

cddl tx where
  transaction_input = [transaction_id : hash32, index : uint]
  hash32 = bytes .size 32

#guard validate tx (.array [.bytes (List.replicate 32 0), 0])

-- A successful check becomes a proof against the semantics.
example : Valid tx (.array [.bytes (List.replicate 32 0), 0]) :=
  validate_sound (fuel := 8) (by decide +kernel)
```

## What is here

| File | Contents |
| --- | --- |
| `Cwytch/CBOR.lean` | CBOR data items (the data model, not the encoding) |
| `Cwytch/Ast.lean` | The core CDDL fragment: types, groups, occurrence indicators, rules |
| `Cwytch/Semantics.lean` | `HasTy S t v`: what it means for `v` to match `t`, as inductive relations |
| `Cwytch/Validator.lean` | An executable validator (list-of-successes matching, with fuel) |
| `Cwytch/Soundness.lean` | `validate_sound : validate S v fuel = true → Valid S v`, with no `sorry` |
| `Cwytch/Syntax.lean` | The `cddl name where ...` and `cddl_schema` commands |
| `Cwytch/Syntax/Env.lean` | The record of rules defined so far, which lets blocks refer to each other |
| `CwytchTest/Crypto.lean` | Crypto rules and generic helpers (`set<a>`, ...), as a module of their own |
| `CwytchTest/Conway.lean` | A slice of the Conway ledger CDDL that imports them, with positive and negative examples |
| `CwytchTest/Errors.lean` | Schema mistakes that are reported as compile errors |

## Covered so far

* Types: prelude types (`uint`, `nint`, `int`, `tstr`, `bstr`, `bool`, `null`, ...),
  integer and text literals, ranges (bounds can name integer rules), `/`,
  arrays, maps, `#6.n(t)` tags, and `.size`.
* Groups: sequences, `//`, `?`, `*`, `+`, `n*m`, bareword and literal keys,
  `=>`, and references to group rules.
* Generics: `set<a> = #6.258([* a]) / [* a]` and `set<transaction_input>`.
  Generic rules stay generic in the AST (`Ty.param`), and arguments are
  substituted when a reference is unfolded.
* Names are checked when the file compiles: an unknown name, a group used as a
  type, a duplicate rule and the wrong number of generic arguments are errors
  at that name.

## Modularity

Each rule is a Lean constant, so CDDL is shared with Lean's own modules:

```lean
-- Crypto.lean
cddl Crypto where
  hash32 = bytes .size 32

-- Ledger.lean
import Crypto

open Crypto in
cddl Ledger where
  transaction_input = [transaction_id : hash32, index : uint]

cddl_schema inputSchema := Ledger.transaction_input
```

`cddl Ledger where ...` defines `Ledger.transaction_input` and a schema
`Ledger` with the block's rules plus everything they use. `cddl_schema`
collects a schema rooted at any rule, following references across modules,
much like Huddle's `collectFrom`. If two different rules with the same CDDL
name end up in one schema, that's an error.

## Not yet

* Sockets (`$x /=`), unwrapping (`~`), cuts (`^`), and occurrence
  indicators on parenthesised groups.
* Control operators other than `.size`.
* Floats and the CBOR binary encoding.
* Names with `-`, `$` or `@`, which aren't Lean identifiers. A custom
  identifier parser could lift this.
* Generic arguments that are groups, and generic parameters as range bounds.
* Renaming on import: a schema can't hold two rules with the same CDDL name.
* Completeness of the validator. In maps, a repeated entry takes the first
  matching key each time, so a wildcard entry listed before a specific one can
  cause a false rejection. Map keys aren't checked for uniqueness.

## Possible next steps

* A CBOR decoder with a proved encode/decode round trip, so data can come in
  as bytes.
* Differential testing against cuddle's validator on generated data.
* A generator, with a proof that everything it produces is valid.
* Schema inclusion ("is every Babbage value still valid under Conway?") for
  the fragment without control operators.
* Reading `.cddl` files into a `Schema` while the file compiles.

## Building

```
nix develop   # or `direnv allow`: elan, lean-tui and lean-prism
lake build
lake test
```

The Lean version is pinned in `lean-toolchain` (v4.35.0, the version
lean-prism supports).
