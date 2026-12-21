# 11. Distinct map keys are a condition on the data

Date: 2026-12-21

## Status

Accepted. Refines ADR 0010's note on duplicate keys.

## Context

RFC 8949 §5.6 says that a map with two equal keys is not valid CBOR. Until
now, Cwtch checked this only where a map type matched a map: the semantics
had a `mapDup` rule, and the validator checked the keys in every map match.
A map that no map type looked at could hold a key twice and still be valid:
`{1: 1, 1: 2}` matched `any`, `[any]` and `any .ne 0`, and the same was true
under `.eq` and in a map's keys.

## Decision

* **Validity includes distinct keys.** `Valid S v` is now
  `v.distinct = true ∧ Nonempty (Matches S (.ref S.root []) v true)`.
  `CBOR.distinct` says that every map in `v`, at any depth and in keys too,
  has distinct keys, as data items compare (`CBOR.dupKey?`).
* **Matching doesn't look at keys.** The `map` rule loses its premise and
  `mapDup` goes. The validator's map case no longer checks the keys.
* **Checked once per data item.** `checkRoot` checks the whole value once,
  then matches it. What a `.cbor` or `.cborseq` byte string holds is a data
  item of its own, only known when matching decodes it, so the `cbor` rule
  requires it to be distinct, and a new `cborDup` rule fails it otherwise.
* **One verdict for a whole value.** `validate`, generation, encoding
  variants and near misses all use `checkRoot`, so none of them can accept a
  value that is not valid. Soundness and completeness are restated for it.
* **Explanations** point at the map with the repeated key, whatever the
  schema says about it, and say which key.

## Consequences

* Stricter: data with a key twice anywhere is invalid, as RFC 8949 says. Data
  that was valid before and has distinct keys everywhere is unaffected.
* The distinct-keys rule of encoding profiles (ADR 0010) still exists, for
  `validate --encoding`. For data that validates, it can't fail any more, so
  it only matters for data that is checked for its encoding alone.
* Two fewer rules in the semantics and the proofs. `Valid` is no longer only a
  derivation, so code that needs a verdict for a whole value uses `checkRoot`
  (or `validate`), not `checkTy` at the root.
