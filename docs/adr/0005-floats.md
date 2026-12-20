# 5. Floats are bit patterns with a width, compared exactly

Date: 2026-12-20

## Status

Accepted

## Context

The data model had no floats. Lean's `Float` is a poor fit: it has no
decidable equality (NaN), and it only knows double precision, while CDDL's
prelude distinguishes encodings (`float16 = #7.25`, `float32 = #7.26`,
`float64 = #7.27`). CDDL also compares numbers: float literals (`1.5`),
ranges over floats (`0.0 .. 1.0`), and controls such as `number .ge 0`.

## Decision

* A float in the data model is `CBOR.float (w : FloatWidth) (bits : Nat)`:
  the width it was encoded with, and its IEEE 754 bit pattern. Equality is
  exact and decidable, and decoding and encoding round-trip exactly (the
  round-trip proof covers floats).
* Values are compared exactly. A finite float is `m * 2^e` and a CDDL decimal
  literal is `n * 10^k`; both are `s * 2^p * 5^q` (`Num`), and comparing two
  of them is integer arithmetic. Infinities compare beyond every number; NaN
  is unordered (it matches no comparison but `.ne`); `-0.0` equals `0.0`.
* A decimal literal compared with a float stands for the float of that
  float's width nearest to it (ties to even), as an encoder would write it:
  `1.1` is not exact in binary, but the encoding of 1.1 matches `1.1`, and lies
  within `0.0 .. 1.1`. After that rounding, comparisons are exact. Integers
  are compared with integers exactly.
* Numeric types are not mixed: an integer literal or range matches integers,
  a float literal or range matches floats (RFC 8610 §3.8.6: numbers are equal
  only if "they are both integers or both floating-point values"). The
  comparison controls (`.lt` and so on) compare the value of any number.

## Consequences

* `float16`, `float32` and `float64` match the encoding width, as RFC 8610
  defines them; `float` matches any of them, and `number` any int or float.
* No floating-point arithmetic, so no rounding in validation; numbers can get
  large inside a comparison (exponents up to about 1000 for doubles), which
  integer arithmetic handles.
* Diagnostic notation shows floats exactly, which can be long for values such
  as 1.1, which have no short exact decimal.
