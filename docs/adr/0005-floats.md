# 5. Floats are bit patterns with a width; literals are their nearest double

Date: 2026-12-20

## Status

Accepted. Revised the same day: `float16` and friends are sets of values, not
encoding widths, and a literal stands for its nearest double (it was rounded
to the width of the data it was compared with).

## Context

The data model had no floats. Lean's `Float` is a poor fit: it has no
decidable equality (NaN), and it only knows double precision. CDDL names
floats by precision (`float16 = #7.25`, `float32 = #7.26`, `float64 = #7.27`)
and compares numbers: float literals (`1.5`), ranges over floats
(`0.0 .. 1.0`), and controls such as `number .ge 0`.

RFC 8610 §2.2.3 says `#7.25` "specifies the set of values that can be
represented as half-precision floats; it does not mandate that these values
also do have to be serialized as half-precision floats". The width a float
was encoded with is a serialisation detail, as in RFC 8949's data model, so
matching mustn't depend on it.

Most decimal literals (`1.1`) have no exact binary value, and RFC 8610 doesn't
say which float one stands for. The candidates were:

* the double nearest to it;
* its exact decimal value, which no float equals, so `x = 1.1` matches
  nothing, and the double 0.1 satisfies `.gt 0.1`;
* the float nearest to it at the width of the data (the first version of this
  ADR), which makes matching depend on the encoding: the half nearest 1.1
  matches `1.1`, the same number sent as a double doesn't;
* the float nearest to it at any width, which turns one literal into up to
  three values (against §3.8.6's "containing just that single value") and
  needs an arbitrary rule for range bounds.

## Decision

* A float in the data model is `CBOR.float (w : FloatWidth) (bits : Nat)`:
  the width it was encoded with, and its IEEE 754 bit pattern. Equality is
  exact and decidable, and decoding and encoding round-trip exactly (the
  round-trip proof covers floats). The width is kept so data can be written
  back as it came, but matching uses only the value.
* `float16`, `float32` and `float64` (`#7.25`, `#7.26`, `#7.27`) match a float
  whose value a float of that width can hold exactly, whatever width it was
  encoded with. Infinities and NaN fit every width.
* A float literal stands for the double nearest to it (ties to even), as CBOR
  diagnostic notation reads it. The resolver rounds it once; a literal beyond
  the range of doubles (`1e400`) is an error, not an infinity.
* Values are compared exactly. A finite float is `m * 2^e` and a decimal is
  `n * 10^k`; both are `s * 2^p * 5^q` (`Num`), and comparing two of them is
  integer arithmetic. Infinities compare beyond every number; NaN is
  unordered (it satisfies no comparison but `.ne`); `-0.0` equals `0.0`.
* Literals and ranges don't mix kinds of number: `1` includes no float and
  `1.5` no integer (§2.2.1), and a range is between integers or between floats
  (§2.2.2.1). The comparison controls compare the value of any number.

## Consequences

* A sender that only writes single precision sends 1.10000002384185791015625
  for 1.1, which doesn't match `1.1` and doesn't fit under a bound of `1.1`.
  It is a different number, so this is right, but it can surprise: the
  explanation of such a failure says that the data is the literal rounded to
  a narrower width, and schemas can use values exact in binary (`1.5`,
  `0x1.19999ap0`) or ranges.
* No floating-point arithmetic, so no rounding in validation; numbers can get
  large inside a comparison (exponents up to about 1000 for doubles), which
  integer arithmetic handles.
* Floats are printed as the shortest decimal that rounds back to their value
  as a double, as RFC 8949 Appendix A writes them: the double nearest 1.1 is
  `1.1`, the single nearest it `1.100000023841858`, so the difference shows.
