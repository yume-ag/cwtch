# Benchmarks

Inputs that once made cwtch slow, hang or crash, kept so that a change can be
checked against them, and the scripts CI runs on them
(`.github/workflows/ci.yml`).

* `schemas/` holds the small fixed schemas.
* `lake exe bench-gen KIND N OUT` writes the inputs that grow with a size N:
  CBOR data and long CDDL texts. It doesn't use cwtch. Run it with no
  arguments for the list of kinds.
* `guards.sh` fails when a case grows faster than it should. Each ratio guard
  runs a case at size n and 4n and compares the times: about ×4 is linear,
  ×16 quadratic, and the limit for a linear case is ×6. A ratio doesn't
  depend on how fast the machine is, so it holds on a shared CI runner. Time
  guards run a case where exponential growth would never finish, under a time
  limit. It takes about 15 s, and CI runs it on every push and pull request.
* `trend.sh` measures the everyday workload on Conway and the larger inputs
  with hyperfine, for the history CI keeps (see below). It never fails on a
  slow result.

```sh
lake build cwtch bench-gen
bench/guards.sh
bench/trend.sh /tmp/results      # needs hyperfine 2, jq and curl (the dev shell has them)
```

To try one case by hand:

```sh
.lake/build/bin/bench-gen pegnest 40 /tmp/peg.cbor
time .lake/build/bin/cwtch validate --cbor /tmp/peg.cbor bench/schemas/peg-group.cddl
```

Use `timeout` and, for the large inputs, `ulimit -v` in a subshell.

## The history

On every push to `main`, CI runs `trend.sh` and adds its results to the
`gh-pages` branch with
[github-action-benchmark](https://github.com/benchmark-action/github-action-benchmark),
which draws a chart per benchmark at <https://yume-ag.github.io/cwtch/bench/>.
There are three measures:

* **Time**, the median of 10 runs. On a shared runner it can vary by 10–20%
  from one run to the next, so only a change of more than ×1.5 is flagged.
* **Instructions**, the CPU instructions counted, when the runner allows it.
  The count barely varies between runs, so a change of more than ×1.1 is
  flagged. It ignores cache misses and memory stalls, which time sees.
* **Peak memory**, flagged above ×1.25.

A flagged change gets a comment on the commit; it never fails the build. A
pull request's benchmarks are compared with `main`'s in the job's summary,
and not recorded. Every run's results, with hyperfine's own JSON, are kept
as an artifact of the run for a while.

The Conway schema comes from
[cuddle](https://github.com/IntersectMBO/cuddle) (Apache-2.0):
`trend.sh` downloads `example/cddl-files/conway.cddl` at a fixed revision
and checks its hash.

## Cases

Times are from 2026-12-21 and 22, single runs on a shared 8-core machine: a
guide to the size of a change, not exact figures. "Before" is the release built
from 1ba6252, before the performance work, unless it says otherwise.
Some cases got faster still with later changes (`map 32000` on
`group-map.cddl` takes 0.03 s now); the history above has current figures.

### Validation

| Data | Schema | Guards against | Before | After |
|---|---|---|---|---|
| `arr 10000000` | `any.cddl`, `int-array.cddl` | stack overflow in the decoder and in repetition | crash | 1.4 s, 1.8 s |
| `iarr 10000000` | `any.cddl` | the same, for indefinite lengths | crash | 1.25 s |
| `bstr 20000000` | `any.cddl` | memory per byte of strings | 808 MB | 505 MB |
| `map 300000`, `map 2000000` | `any.cddl` | quadratic duplicate-key check | > 120 s | 0.2 s, 1.8 s |
| `map 300000` with `--encoding deterministic` | `any.cddl` | the same, checked twice | > 120 s | 0.5 s |
| `mapkeys 30000` | `any.cddl` | quadratic comparison of map keys | 18 s | 0.06 s |
| `arr 32000` | `group-array.cddl` | quadratic group repetition | 2.55 s | 0.011 s |
| `map 32000` | `group-map.cddl` | the same in maps | 14.2 s | 5.3 s |
| `strs 100000` | `regex-array.cddl` | compiling a regex for every string | 50.8 s | 0.25 s |
| `cbornest 1000` with `--encoding deterministic` | `cbor-nest.cddl` | re-decoding every level for each `.cbor`, and building its derivation by checking each part again; grows as n², as plain validation does (each level's bytes are copied) | 24.4 s | 0.11 s |
| `pegnest 40` | `peg-group.cddl`, `peg-type.cddl` | ordered choices repeating checks (ADR 0012) | > 30 s | 0.007 s |
| `peginline 40` | `peg-inline.cddl` | the same, through an inline array | > 30 s (d352c09b) | 0.006 s |
| `pegembed 40` | `peg-embedded.cddl` | the same, through embedded CBOR | > 30 s (d352c09b) | 0.005 s |
| `pegembedalts 18`, `20` | `peg-embedded-alts.cddl` | **known limit** of ADR 0012: still doubles per level | 0.4 s, 1.6 s (d352c09b) | 0.7 s, 2.8 s |
| `pegflat 20`, `24` | `bench-gen pegchain 20`, `24` | chains of group rules: exponential in the schema, by design | 0.43 s, 7.0 s | 0.40 s, 6.5 s |
| `arr 10000000` | `recursive-array.cddl` | the cost of ADR 0012's table on a recursive schema | 1.6 s (d352c09b) | 3.4 s |
| `arr 1000000` | `bench-gen lookup 3000` | linear rule lookup | 17.3 s | 1.4 s |

### Schemas: `check`, `rules`, `format`

| Schema | Guards against | Before | After |
|---|---|---|---|
| `bench-gen long 8000` (one line) | quadratic positions on long lines | 11.0 s | 0.04 s |
| `bench-gen parens 100000` | the same, for nesting on one line | timeout | 0.36 s |
| `bench-gen parens 3000` with `format` | `format` building every line in full | 1.35 s | 0.02 s |
| `bench-gen generic-args 18` | exponential resolution of generic arguments | 2.2 s | 0.007 s |
| `bench-gen chain 3000` | cubic kinds on alias chains | 31.9 s | 0.03 s |
| `regex-huge.cddl` | a regex that expands to a billion states | timeout | refused at `check` |

### Generation

| Command | Guards against | Before | After |
|---|---|---|---|
| `generate size-huge.cddl` | building a string of a billion bytes | out of memory | capped at 64 KiB |
| `generate --rule transaction --invalid --count 300` on Conway | building every near miss up front | 19.9 s | 5.7 s |
| `generate --rule block --variants --count 100` on Conway | re-checking whole trees per variant | 14.7 s | 0.89 s |

The everyday workload is validating 2,000 generated Conway `transaction`s:
0.23 s before ADR 0012, 0.29 s after.
