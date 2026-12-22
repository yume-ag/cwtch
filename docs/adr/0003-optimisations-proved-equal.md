# 3. Optimisations are proved equal to the definitions they replace

Date: 2026-12-19

## Status

Accepted

## Context

The validator is proved sound: `validate_sound : validate S v fuel = true →
Valid S v`. Its definitions are written to be easy to prove things about, not
to be fast, and some are quadratic (for instance `arrReps`, on long arrays).

Soundness is the only property proved about the validator, and it is not
enough to keep an optimisation honest. A validator that always says `false` is
sound. An optimisation that, say, took a greedy shortcut and so rejected some
valid data would still satisfy `validate_sound`, and nothing would catch it.
What we want from an optimisation is that it changes how fast the validator
runs, and nothing else.

## Decision

* The simple definitions stay as they are. They are the reference: the
  soundness proof, and `decide +kernel` proofs of validity, use them.
* A faster version is a separate definition, swapped in for compiled code
  (and `#eval`) with `@[csimp]`. Lean accepts `@[csimp]` only on a theorem
  `@reference = @fast`, so every optimisation comes with a proof that it
  computes the same function.
* The `@[csimp]` theorem goes right after the reference definition, before
  any code that uses it is compiled.
* A fast version must not call its own reference (directly or by sharing a
  recursive helper), since the compiler would replace that call with the
  fast version again.

## Consequences

* Optimisations can't change what is accepted or rejected, and existing
  proofs don't need to change.
* Kernel proofs still evaluate the reference definitions, so they don't get
  faster; they are run on small data.
* Each optimisation costs an equality proof.

## Note, 2026-12-22

"Soundness is the only property proved" no longer holds: matching became
deterministic (ADR 0004), and completeness is proved too
(`valid_iff_validate`). Completeness would catch an optimisation that rejected
valid data, but only if it were proved again about the optimised definition.
Proving each optimisation equal to the reference keeps both theorems about
one small, readable definition, so the decision stands.
