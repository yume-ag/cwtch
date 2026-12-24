# CDDL in Lean

CDDL can be written in Lean source (`cddl` blocks) or read from `.cddl` files
(`cddl_file`). Either way each rule becomes a Lean constant, so schemas are
shared through Lean's own modules.

## `cddl` blocks

The body of a `cddl N where` block is CDDL, exactly as in a `.cddl` file,
read by the same parser and resolver:

```lean
cddl Net where
  ; A comment before a rule becomes the docstring of its constant.
  $address /= [4, bytes .size 4]
  $address /= [6, bytes .size 16]
  packet = { src: $address  dst: $address  ? time-to-live: 0 .. 255 }
```

The body runs up to the first line that starts in column 0, so rules must be
indented. Comments inside a block are CDDL comments (`;`), not Lean ones
(`--`). Errors point at the offending token in the Lean file.

## Reading `.cddl` files

In Lean:

```lean
cddl_file conway "conway.cddl"          -- relative to this Lean file
cddl_file conway "crypto.cddl" "conway.cddl"   -- several files, read as one
```

defines a constant per rule (`conway.transaction_body`, `conway.«$hash32»`)
and a schema `conway` rooted at the first rule, just as a `cddl` block does.
`cddl_schema` and later `cddl` blocks can use these rules. Errors in the
file are compile errors. Rules that use what the core can't express yet are
left out with a warning, along with the rules that depend on them, so the
rest of a large schema stays usable.

Lake can't see from a Lean file that it reads `.cddl` files, so tell it in
the lakefile: an `input_dir` (or `input_file`) target for the files, listed in
the library's `needs`. Changing one of them then rebuilds the library's
modules. This repository does that for its tests:

```toml
[[input_dir]]
name = "testCddl"
path = "CwtchTest/cddl"
text = true
filter = {extension = ["cddl"]}

[[lean_lib]]
name = "CwtchTest"
needs = ["testCddl"]
```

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
