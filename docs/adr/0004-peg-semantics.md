# 4. Matching follows RFC 8610's PEG semantics

Date: 2026-12-19

## Status

Accepted. Changes what validates: see Consequences.

## Context

Until now, `Cwtch.Semantics` read CDDL generatively: a repetition could
match any number of items, both sides of a choice counted, and a map entry
could be matched by any group entry whose key and value fit. The validator
searched all of these possibilities (a list of successes).

Two problems followed.

* **Cost.** A map matched by several repeated entries with interleaved keys,
  such as `{* tstr => uint, * uint => uint}`, made the search roughly cubic
  in time and memory: 4,000 entries needed 20 GB.
* **It isn't what RFC 8610 says.** Appendix A defines matching as a parsing
  expression grammar (PEG): occurrence indicators are greedy ("`*a a` never
  can match anything") and choices are ordered. For maps, §3.5.3 says that
  for each pair the PEG would try, a matching member is picked out of the
  whole map. §3.5.4 adds cuts: a `^`, or a `:` key, locks in the first member
  whose key matches, and if its value then doesn't match, the whole map
  fails. Cwtch accepted data the RFC rejects, such as `[1, 2]` for
  `[* uint, uint]`.

## Decision

Matching follows the RFC's PEG semantics.

* **Arrays.** A repetition takes items greedily, as many as match up to its
  upper bound, and then checks its lower bound. A choice `a // b` tries `b`
  only if `a` fails. A sequence never goes back into an earlier part.
* **Maps.** Each pick takes, out of the remaining members, the first one in
  the map's order that matches. The RFC leaves open which matching member is
  picked; the first is the simplest deterministic choice, and with distinct
  keys it rarely matters. A repetition picks greedily.
* **Cuts.** `Group.kv` gains a cut flag, set for `^ =>` and for `:` keys
  (bareword and literal keys alike, as in RFC 8610). A pick for an entry
  with a cut takes the first member whose key matches. If that member's value
  doesn't match, the whole map fails, and no other choice is tried.
* **The semantics as outcomes.** A greedy repetition stops at an item that
  does not match, so the rules need "doesn't match" as a premise. An
  inductive definition can't use a negated premise, so, as in the usual
  formalisations of PEGs, each judgement relates its input to an outcome:
  types to `true` or `false`, array groups to the rest of the array or
  failure, and map groups to the rest of the map, failure, or a cut failure.
* **The validator** computes these outcomes, with fuel. It distinguishes
  running out of fuel from a result, since treating it as "doesn't match"
  would change what a greedy repetition or an ordered choice does. The
  reference version picks map members one at a time, as the RFC describes. A
  one-pass version, proved equal, is swapped in for compiled code (ADR 0003).
* **Proofs.** Soundness, as before. Because matching is now deterministic,
  completeness can be proved too: data that matches is accepted given enough
  fuel. Determinism of the semantics follows.

## Consequences

* Matching takes time linear in the data (times the size of the schema),
  with no search over counts or choices.
* Cuts are enforced: `{? "a": uint, * tstr => any}` rejects `{"a": "x"}`.
* Stricter than before, as the RFC is. These no longer match:
  `[* uint, uint]` against `[1, 2]`; `[? uint, uint]` against `[1]`;
  `{* tstr => any, "a" => uint}` against `{"a": 1}`, since the wildcard takes
  `"a"` first. Schemas should list specific entries before wildcards, as the
  RFC recommends.
* The semantics has more rules, since each judgement has its failing cases
  spelled out.
* Supersedes the note in `Cwtch.Semantics` that there are no cuts, and the
  README's notes on cuts and on the validator's incompleteness for maps.

## Note, 2026-12-21

"With distinct keys it rarely matters" is too strong. With
`{ 1*1 tstr => any, "x" => uint }`, `{"y": 2, "x": 1}` matches, but
`{"x": 1, "y": 2}` doesn't: the wildcard picks `"x"` first, and then nothing
is left for `"x" => uint`. RFC 8949 gives a map's entries no order, so writing
data with its keys sorted (ADR 0010) can change a verdict. In Conway it never
did, over 3,271 generated values.

## Note, 2026-12-24: picks stay in the map's order

RFC 8610 §3.5.3 covers this case: "a matching member is picked out of the
entire map", without saying which. Its example, `{ int => int, int => 6 }`
against `{3: 5, 4: 6}`, is "indeterminate, but does matter". It calls this
"pathological non-determinism", caused by putting "more general" before "more
specific" when the general entry takes only some of the members it could.
The RFC leaves the outcome undefined and urges schema writers not to write
such schemas. `{ 1*1 tstr => any, "x" => uint }` is that case, so taking the
first member in the map's order is one of the outcomes the RFC allows.

RFC 8949 §5.6 says a protocol "MUST NOT specify that changing the key/value
pair order in a map changes the semantics". That rule binds the protocol,
here the schema, not the validator: with such a schema the dependence on
order comes from the schema, as RFC 8610 §3.5.3 warns.

The alternatives were picking members independently of order, which needs a
search or a canonical order, and matching against the entries sorted, which
makes the pick arbitrary. Each would settle something the RFC leaves open, at
a cost in proofs and speed.

## Note, 2026-12-21: cost

"Matching takes time linear in the data" is wrong. An ordered choice whose
alternatives begin with the same recursive part checks that part once per
alternative, so the work can double with each level of nesting in the data.
ADR 0012 bounds it by remembering checks of recursive types per data item.
