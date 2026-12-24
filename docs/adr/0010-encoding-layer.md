# 10. Encodings are data, and profiles are rules on them

Date: 2026-12-21

## Status

Accepted. Implemented: `Encoded` (Cwtch/CBOR/Encoded.lean), the decoder
(Cwtch/CBOR/Decode.lean, RoundTrip.lean), profiles (Cwtch/CBOR/Profile.lean),
`validate --encoding` (Cwtch/Strict.lean), writing in a profile
(Cwtch/CBOR/Write.lean, `generate --encoding`) and encoding variants
(Cwtch/CBOR/Variant.lean, Cwtch/Variants.lean, `generate --variants`).
Embedded CBOR is checked only for valid data, whose derivation says which
byte strings hold CBOR; variants change only the outer encoding.

## Context

Cwtch works on the CBOR data model: validation, explanation and generation
all see a `CBOR` value. The bytes reach it through `Decode`, which accepts any
well-formed encoding (indefinite lengths, chunked strings, arguments written
longer than needed) and keeps none of those choices. `Encode` writes one
encoding, preferred serialization (RFC 8949 §4.2.1 without key sorting), and
`RoundTrip` proves only that the decoder reads that encoding back.

Several things wanted next live at the level of encodings, not values:

* **Encoding variants**: other encodings of a valid value, which must be
  shown to decode to the same value. They were going to be a generator
  feature (task "Generate encoding variants of valid values").
* **Strict decoding**: rejecting what a consumer doesn't accept, such as
  indefinite lengths or arguments written longer than needed. The dataset audit
  found 5,404 samples labelled invalid only because of indefinite lengths;
  whether that is right depends on which encodings the consumer accepts,
  which nothing in Cwtch can state.
* **Canonical encodings**: checking and writing deterministic encoding
  (RFC 8949 §4.2.1, with keys sorted bytewise) or the older length-first
  canonical form (RFC 7049 §3.9, RFC 8949 §4.2.3).
* **Showing encodings**: diagnostic notation that says how an item was
  written, using the encoding indicators of RFC 8610 Appendix G (`_` for
  indefinite length, `_0` to `_3` for the width of an argument).

Each of these could be done on its own (a generator that writes bytes
directly, a strict flag inside the decoder, a sort inside the encoder). Then
each would have its own idea of what the encoding choices are, and the
decoder's handling of everything but preferred serialization would stay
unproved.

## Decision

* **An encoded item is data.** `CBOR.Encoded` is a tree recording every
  choice an encoder makes:
  * how each argument (integer, length, tag number) is written: in the
    initial byte, or in 1, 2, 4 or 8 following bytes;
  * definite or indefinite length for arrays, maps and strings, and for an
    indefinite-length string its chunks, each with its own head;
  * map entries in the order they are written;
  * the width of each float.

  A text string is split into chunks only between code points (RFC 8949
  §3.2.3), so its chunks are strings. Simple values leave no choice: below 24
  they are in the initial byte, from 32 in the byte after it, and nothing
  else is well-formed (RFC 8949 §3.3).

  `forget : Encoded → CBOR` gives the value, and `serialize : Encoded →
  List UInt8` gives the bytes.
* **The decoder returns an `Encoded`.** Two theorems cover the decoder:
  * decoding `serialize e` gives `e`, for every well-formed `e` (arguments
    fit their widths, nesting within `maxDepth`);
  * whatever decodes re-serializes to the bytes it came from.

  Together they say that the well-formed encodings of a value are exactly
  the `Encoded` trees that forget to it. There is one decoder: the decoding
  used by validation (`decode`) is `forget` of it.
* **The encoder is `serialize` of a chosen encoding.** `preferred : CBOR →
  Encoded` chooses preferred serialization, and the current encoder is
  `serialize ∘ preferred`. Its round-trip theorem becomes a corollary of the
  general one. Writing in a profile is the same choice with map keys sorted
  and floats narrowed (`writeWith`).
* **Profiles are rules on `Encoded`, each decidable.** The rules:
  * definite lengths only;
  * shortest arguments;
  * map key order: any, bytewise on encoded keys (RFC 8949 §4.2.1), or
    length-first (RFC 7049 §3.9);
  * shortest float width that holds the value exactly;
  * no duplicate map keys.

  A profile picks some of them. The named ones are `well-formed` (no rules),
  `preferred`, `deterministic` and `canonical-7049`. Checking an encoding
  against a profile gives the first rule broken, with the byte offset and
  the path in the value.
* **Profiles apply inside embedded CBOR.** The content of a `.cbor` or
  `.cborseq` byte string is checked against the same profile as the data
  around it, since one producer wrote both.
* **Profiles are generic.** Cwtch ships the profiles of the RFCs and lets the
  rules be combined. It has no profile for a particular application;
  "Cardano doesn't accept indefinite lengths here" is for the application to
  state with the rules.

### What uses it

* `validate --encoding <profile>` decodes strictly. Its results tell apart
  bytes that are malformed, an encoding the profile doesn't allow, and data
  the schema rejects.
* The generator produces encoding variants of valid values, labelled with the
  profiles each meets, and encoding near misses: valid data in an encoding
  that breaks exactly one rule of a profile.
* Anything that writes data (`generate`, and later others) can write it in a
  given profile, which for `deterministic` means sorting map keys.
* Diagnostic notation can show encoding indicators, so a variant is shown
  with how it differs.

### Alternatives

* **Variants as a generator feature**: rewriting bytes, with a proof per
  rewrite that it decodes to the same value. It is simpler for that one use,
  but strict decoding and canonical checks would each need their own account
  of encodings, and most of the proof work would be done three times.
* **Strictness as decoder flags**: rejecting during decoding. It is cheap,
  but each flag makes the decoder and its proofs more complicated. A check on
  `Encoded` keeps the decoder single and gives better messages: the path as
  well as the offset.
* **Encoding annotations on `CBOR`**: adding the choices to the value type
  itself. That would make values with the same data model value different
  under `=`, which everything that compares values would then have to work
  around.

### Questions settled here

* **Float width** is an encoding choice. ADR 0005 already says matching
  ignores it; `CBOR.float` keeps the width so that data can be written back
  as it came. That stays for now. `Encoded` holds the width as well, and
  `forget` copies it, so the "shortest float" rule doesn't affect validation.
  Removing the width from `CBOR` is left for later.
* **Duplicate keys** are both a data-model question (RFC 8949 §5.6 says maps
  with them are not valid) and a rule that a strict decoder applies. Map
  values are lists of pairs and can hold duplicates; validation keeps its
  own handling, and the profile rule is for rejecting them at decoding.
  (Later: validation requires distinct keys everywhere, see ADR 0011.)
* **Integers and big numbers.** Some deterministic profiles require a plain
  integer instead of a bignum tag when the value fits. That equates two
  different data-model values (`2(h'01')` and `1`), so it is not a rule on
  encodings and is left out.

## Consequences

* The decoder is proved right for every well-formed encoding, not only for
  what Cwtch writes.
* Encoding variants that change only how items are written (arguments,
  lengths, chunks) decode to the same value by construction
  (`Change.forget_at`), so they stay valid with no proof per kind of
  variant. A wider float or swapped map entries change Cwtch's data item
  (the float's width, the entries' order), so those are checked again.
* Strict decoding and encoding to a profile share one definition of each rule.
* Decoding builds a tree that records encoding choices and then the value,
  which costs time and memory. On a 22 MB array of a million small maps,
  validation took about 0.3 s longer (1.3 s against 1.0 s with `any`, 1.9 s
  against 1.6 s with a schema for the maps) and used 6% more memory. On inputs
  of a few kilobytes it doesn't show. A separate decoder that builds only the
  value would need its own proof that it agrees with this one; it can be
  added if the cost matters.
* Results of validation gain a third kind of failure (encoding not allowed),
  which the JSON Lines output has to show.
* Writing in a profile can change the data model value: sorting reorders a
  map's entries, and narrowing changes a float's width. Validation ignores
  float width (ADR 0005), but map matching follows the entries' order (ADR
  0004), so a map that matches may not match once its keys are sorted
  (`{ 1*1 tstr => any, "x" => uint }` takes `"x"` for the wildcard if it comes
  first). Writers check the verdict again. RFC 8949 says a map's entries
  have no order, so this is a place where the PEG reading of maps and the
  data model disagree. RFC 8610 §3.5.3 leaves the pick open for such
  schemas (see ADR 0004, note of 2026-12-24).
* Narrowing a float converts its bit pattern. The conversion is tested for
  every half and for sampled singles, not proved; `meets` checks the result.
