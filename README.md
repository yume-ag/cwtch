# cwtch

CDDL ([RFC 8610](https://www.rfc-editor.org/rfc/rfc8610)) in Lean 4: a
formal meaning for schemas that follows RFC 8610's PEG semantics, a
validator proved sound and complete against that meaning,
CDDL notation embedded in Lean source, a reader for ordinary `.cddl` files,
and a command-line tool.

This is an early spike that explores what a Lean take on
[cuddle](https://github.com/IntersectMBO/cuddle) could offer. The reader
accepts the whole RFC 8610 grammar, but the validator covers a core fragment
of CDDL, not the whole language.

```lean
import Cwtch
open Cwtch

cddl tx where
  transaction_input = [transaction_id : hash32, index : uint]
  hash32 = bytes .size 32

#guard validate tx (.array [.bytes (List.replicate 32 0), 0])

-- A successful check becomes a proof against the semantics.
example : Valid tx (.array [.bytes (List.replicate 32 0), 0]) :=
  validate_sound (fuel := 8) (by decide +kernel)
```

## What it does

* **A formal meaning for CDDL.** Matching follows the parsing expression
  grammar of RFC 8610: greedy repetition, ordered choice, map picks and cuts.
  The validator is proved sound and complete against it, so a successful check
  is a proof, and a refusal means the data isn't valid. See
  [the CDDL covered, and how matching works](docs/cddl.md).
* **CDDL in Lean.** `cddl` blocks hold CDDL as written, `cddl_file` reads
  `.cddl` files while Lean compiles, and every rule is a Lean constant, shared
  through Lean's modules. See [CDDL in Lean](docs/lean.md).
* **A command-line tool**, `cwtch`, that checks, formats and lists schemas,
  validates CBOR against them, and generates data: valid values, near misses
  that just fail, and the same data written other ways. See
  [the `cwtch` command](docs/cli.md).

When data doesn't match, `cwtch validate` says where and why, on the parts of
the data that failed:

```
$ cwtch validate --cbor example/sensor-too-hot.cbor example/sensor.cddl
invalid: sensor-too-hot.cbor does not match report
  at $[2][1][0]: expected -40..125

✗ $ […] (3 items) : report = [sensor-id: bstr .size 8, taken-at: #6.0(tstr), readings: [*…  ← item 2 should be readings: [* reading]
  ✓ … 2 more, matching
  ✗ [2] […] (2 items) : [* reading]  ← 1 item left over, from item 1
    ✓ … 1 more, matching
    ✗ [1] […] (2 items) : reading = [celsius: -40..125, quality: quality]  ← left over: a repetition of reading stopped here, as this doesn't match it
      ✗ [0] 130 : -40..125  ← expected -40..125
      · … 1 not checked
```

It can also check how data is written against an encoding profile
(`--encoding deterministic`), and `cwtch generate --invalid` makes test data
that should be refused, each value with what was changed and where it fails.

## Documentation

* [The CDDL covered, and how matching works](docs/cddl.md)
* [CDDL in Lean](docs/lean.md): `cddl` blocks, `.cddl` files, modules
* [The `cwtch` command](docs/cli.md), in full
* [What each file holds](docs/layout.md)
* [Decisions](docs/adr/): the reasoning behind the larger choices
* [Examples](example/README.md) to try the command on, and
  [benchmark inputs](bench/README.md)

## Not yet

* `~` and `&` on rules from other `cddl` blocks or modules, and group
  arguments to them.
* Proofs by `decide +kernel` over schemas that reach `.cbor`: the kernel
  can't unfold the decoder, which uses well-founded recursion. Validation
  at run time, and `validate_sound`, are unaffected.
* Renaming on import: a schema can't hold two rules with the same CDDL name.

## Possible next steps

* Validating real Conway transactions: every rule of cuddle's conway.cddl
  can now be used.
* Differential testing against cuddle's validator on generated data.
* Schema inclusion ("is every Babbage value still valid under Conway?") for
  the fragment without control operators.

## Building

```
nix develop   # or `direnv allow`: elan, lean-tui and lean-prism
lake build
lake test
lake build cwtch
```

To build just the `cwtch` tool with Nix, without the dev shell:

```
nix build              # result/bin/cwtch
nix run . -- check example/sensor.cddl
```

This uses nixpkgs' Lean, which must match `lean-toolchain`; the build stops
with an error if they differ. `nix flake check` runs the tests the same way.

CI (`.github/workflows/ci.yml`) does all of this on every push to `main` and
every pull request, smoke-tests the binary, and runs the [benchmarks](bench/README.md):
guards that fail on a case that grows too fast, and a history of timings.

The Lean version is pinned in `lean-toolchain` (v4.35.0, the version
lean-prism supports).
