# 9. Explanations are derivations of the semantics, as data

Date: 2026-12-20

## Status

Accepted. Implemented. Amended by ADR 0011 (`Valid`) and by the note below.

## Context

`explain` says why data doesn't match a schema. It does this by walking the
schema and the data together, next to the validator (`annotateTy`,
`annotArr`, `annotMap`). It asks the validator for small facts: each node's ✓
or ✗ is `checkTy` for that part against that type, and single array entries
use the validator's own `arrReps`. The rest it works out again for itself:
`picksFor` repeats how `mapPick` and `mapReps` choose map members, and its
loops repeat `arrGReps` and `mapGReps`.

So the statuses are right by construction, but the *structure* isn't
proved: nothing guarantees that an item is shown under the entry that
consumed it, or that the member shown as picked is the one the validator
picked. Each change to the validator has to be mirrored in Explain, with
nothing to catch a mismatch.

Yet the semantics already says why data fails. `Matches`, `ArrMatch`,
`MapPick` and the rest have derivations for failures as well as successes
(outcome `false` or `none`): `ArrMatch.altR` holds both failed choices,
`ArrGReps.stop` the attempt that ended a repetition, `MapPick.cut` the member
whose value broke a cut. Explain retells this by hand.

The relations live in `Prop`, though, and a program can't take a proof
apart to build data, so a derivation can't be rendered.

## Decision

* **The relations of the semantics are data.** `Matches`, `BitsOk`,
  `ArrReps`, `ArrMatch`, `ArrGReps`, `MapPick`, `MapReps`, `MapMatch` and
  `MapGReps` are inductive families in `Type`. The propositional view is
  `Nonempty`: `Valid S v := Nonempty (Matches S (.ref S.root []) v true)`,
  and soundness concludes `Nonempty`. Completeness and determinism keep their
  meaning; completeness recurses over derivations as data.
* **A validator that returns derivations** (`Option (Σ b, Matches S t v b)`,
  and the same for groups) is sound by its type. It is proved to give the
  same verdict as `checkTy`, which stays as it is: fast, and evaluable by the
  kernel for `decide +kernel`.
* **Explain renders derivations.** Every structural fact in an explanation —
  what each part was matched against, which entry consumed which items, which
  member each pick took — is read from the derivation. What Explain chooses
  to *highlight* stays a heuristic layer on top, and is labelled as such:
  which failing alternative to describe, the likely culprit member, the note
  about narrower floats.

### Alternatives

* **Share the validator's helpers** (`mapReps` returning its picks,
  `arrGReps` reporting what it consumed) and have Explain call them. Cheaper,
  but Explain would still walk the schema itself, so choices, sequences and
  references would stay mirrored, not shared.
* **A traced validator** returning a trace of its own design. It would copy
  what the derivations already hold, without their guarantee.
* **One family for both sorts**, like a "trees that grow" tree indexed by
  phase: an inductive into `Sort u`, to be a `Prop` or a `Type` as needed.
  Lean rejects an inductive whose sort may or may not be `Prop`. With
  `Nonempty`, one family in `Type` is enough anyway.
* **A copy of the relations in `Type`**, mapped down to the ones in `Prop`.
  About 130 constructors twice, for nothing `Nonempty` doesn't give.

## Consequences

* An explanation can't disagree with the semantics about what happened: it
  is a derivation, rendered.
* The proofs become user-facing: an explanation is the object the soundness
  and completeness theorems are about.
* Derivations store the parts of the data and the types at each node
  (shared, not copied). They are built only when data is rejected, where
  `explain` runs anyway.
* When the validator runs out of fuel there is no derivation, so the
  explanation is a single node saying so, at the root. The walk it replaced
  could point at the node where fuel ran out; a schema that recurses without
  end gets the same message either way.
* The derivation-building validator uses the plain `mapReps`, not its
  one-pass `@[csimp]` replacement; that can follow if failure explanations on
  large maps turn out to be slow.
* Optional annotations on derivations ("trees that grow") aren't needed yet:
  a derivation already holds the part, the type and the rule names that
  Explain shows. Where they would pay off is on the core `Ty`, to carry
  source positions so that an explanation can point at a line of the schema.
  That is a separate change.

## Note, 2026-12-22

* `Valid` is no longer only a derivation: ADR 0011 made it
  `v.distinct = true ∧ Nonempty (Matches S (.ref S.root []) v true)`.
* "They are built only when data is rejected" no longer holds. Generation
  keeps a derivation with each value it prints, near misses are aimed by the
  derivation of a valid value, and `validate --encoding` walks the derivation
  of valid data to find the CBOR its byte strings hold, when the schema can
  embed any. Derivations are built by `sound` from the validator's result, at
  a cost of about the data's size times its nesting depth.

## Note, 2026-12-24

* The validator that returns derivations now exists: `deriveTy` (with
  `deriveArrG` and `deriveMapG`, in `Cwtch/Derive.lean`) mirrors `checkTy`
  step for step and builds each node of the derivation from the derivations
  its steps returned. `deriveTy_fst` proves it gives `checkTy`'s outcome and
  runs out of fuel exactly when `checkTy` does. `derive`, `deriveRoot` and
  `Matches.of` (the derivation of an accepted value) use it; `sound` stays as
  the proof that derivations exist.
* Building a derivation now costs its size, not the data's size times its
  depth: on 200 Conway transactions `validate --encoding preferred` went from
  1.5 s to 0.1 s, `.cbor` nested 1,000 deep with `--encoding deterministic`
  from 4.5 s to 0.11 s, and `--annotate` on arrays nested 800 deep from
  0.5 s to 0.03 s.
* A derivation holds the derivations of the alternatives an ordered choice
  tried and rejected, so where PEG backtracking repeats checks (ADR 0012)
  the derivation itself is exponential in size, and so is building it: the
  validator remembers outcomes, `deriveTy` does not. Annotating `pegnest`
  data still doubles per level, as it did before (now 0.35 s at 18 levels;
  20 took over 20 s).
