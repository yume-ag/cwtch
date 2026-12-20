# 6. A control on a target it isn't defined for is a schema error

Date: 2026-12-20

## Status

Accepted

## Context

RFC 8610 defines each control operator for some targets: `.size` "for text
and byte strings" and "for unsigned integers" (§3.8.1), `.cbor` and
`.cborseq` on byte strings (§3.8.4), and the ordering controls `.lt`, `.le`,
`.gt` and `.ge` "only for numeric types" (§3.8.6). It doesn't say what
`nint .size 1`, `tstr .cborseq [uint]` or `tstr .lt 5` mean.

Such a control could match nothing (the type is empty), or be an error in
the schema. A schema that matches nothing is almost always a mistake, and
data that fails against it would be blamed for the schema's fault.

## Decision

A control on a target it isn't defined for is an error, at the control. The
target is looked at after lowering, through choices (`int .size 1` is fine:
`int` is `uint / nint`, and part of it can be sized) and intersections. A
rule reference or a generic parameter isn't looked into, and is assumed to
be fine, so the check never rejects a schema the RFC defines.

## Consequences

* `nint .size 1`, `[uint] .size 1`, `tstr .cborseq [uint]` and
  `uint .cbor any` are errors that name the control and what it is defined
  for.
* Mistakes behind a rule name (`a = n .size 1  n = nint`) still give a type
  that matches nothing; catching those would need the check to follow
  references.
