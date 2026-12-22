# 12. Checks of recursive types are remembered per data item

Date: 2026-12-21

## Status

Accepted. Corrects ADR 0004's claim about the cost of matching.

## Context

ADR 0004 says matching takes time linear in the data. It doesn't. An ordered
choice whose alternatives begin with the same part checks that part once per
alternative, and when the part recurses into the data, the work doubles at
every level:

```cddl
r = [g]
g = (x, 0 // x, 1)
x = [g] / int
```

Against `[[[…[5, 1]…, 1], 1]]`, the first alternative checks `x` against the
first item, then fails at the `0`. The second checks `x` against the same
item again, and that check has the same problem one level down. Nested 20
deep this takes 0.6 s, 24 deep 10.9 s, and 40 deep, an input of 81 bytes,
doesn't finish. `t = [t, 0] / [t, 1] / int` behaves the same.

Fuel doesn't help. It bounds how deep checks nest, not how many there are, and
the depth here is only twice the data's.

There are two kinds of this blowup.

* **Driven by the data**, as above: the data decides how deep the recursion
  goes, so whoever sends the data decides the cost. This is the one that
  matters for untrusted input.
* **Driven by the schema**: a chain of group rules
  `g1 = (g0, 0 // g0, 1)`, `g2 = (g1, 0 // g1, 1)`, … costs time exponential
  in the length of the chain, but a given schema has a fixed cost per item,
  whatever the data.

Three ways out were considered.

* **A step budget** beside fuel, giving no verdict once spent. This is cheap,
  and bad input fails fast, but valid data of this shape gets no verdict, and
  every theorem gains a parameter. It stops waiting rather than fixing the
  cost.
* **A warning from `cwtch check`** for choices whose alternatives begin with
  the same recursive part. It helps authors, but it is a lint: it can't catch
  every case, so it can't be the defence against hostile data.
* **Remembering results (packrat parsing).** A check of a rule against a data
  item always gives the same outcome, so the second alternative can reuse the
  first one's check of `x` instead of repeating it.

## Decision

The validator remembers, within one validation, the outcome of checking a type
against a data item, for types that can lead back to themselves.

* **Which checks.** Checks of a type that mentions a rule on a cycle of the
  schema's references, type rules and group rules alike. Data can only drive
  recursion through such a cycle, so this covers the first kind of blowup.
  * The check is remembered where it meets a data item, not only at rule
    references. A cycle need not pass through a type rule:
    `g = ([g], 0 // [g], 1)` recurses through the inline array type `[g]`.
  * Whether a type mentions such a rule is worked out once per type, not per
    check. Schemas without recursion pay nothing.
* **The key** is the type, with generic arguments substituted, and the item's
  number.
  * Items are numbered once, in one pass after decoding.
  * Types come from the schema, so the cost of comparing them doesn't depend
    on the data.
  * Values are not compared structurally. A lookup would then cost as much as
    the item, nested parts included, so the total would grow with the number
    of items times the nesting depth: up to 1,000 times the work, the
    decoder's nesting limit. Lean's structural hash isn't keyed either, so
    crafted collisions could make lookups slow.
  * A number costs the same however large the item, and no two items share
    one.
* **Embedded CBOR.** The content of a `.cbor` or `.cborseq` byte string is
  decoded during matching, so its items are numbered as they are decoded,
  in a scope of their own. Otherwise the same shape hidden inside an embedded
  value would be exponential again.
* **Fuel.** An outcome is reused only where fuel monotonicity (Completeness)
  says it is the outcome the reference validator gives at the fuel left. A
  check that ran out of fuel is not remembered.
* **Proved equal.** The remembering validator is proved equal to `checkTy` and
  swapped in with `@[csimp]` (ADR 0003). The semantics, the reference validator
  and the proofs about them are unchanged, and so is every verdict.

## Consequences

* The cost of validation is bounded by the number of recursive types in the
  schema times the number of items, times a factor that depends on the schema
  alone.
* Group-rule chains, the second kind, stay exponential in the length of the
  chain. That is a property of the schema: an author can write
  `(g0, 0 / 1)` instead. A warning from `cwtch check` may come later.
* Validation of recursive schemas does extra work: the table is passed along
  at every item a recursive type is checked against. Conway's `transaction`
  rule is recursive, so almost every item of a transaction pays: validating
  2,000 generated transactions went from 0.23 s to 0.29 s, about 25% slower.
  A flat schema whose one rule is recursive, `x = [* x] / int`, is up to twice
  as slow on 10M items. This was accepted; running the plain checker first
  with a step budget, and the remembering one only when it runs out, would
  win it back if needed.
* Derivations (`sound`) and explanations call `checkTy`, so they gain too, but
  each call keeps its own table.
* **Known limit:** alternatives that decode the same byte string as different
  embedded types, as in `t = bytes .cbor [t, 0] / bytes .cbor [t, 1] / int`,
  stay exponential. Each decode is numbered in a scope of its own, so the
  alternatives share nothing. Remembering decodes per byte string would fix
  it.
