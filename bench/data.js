window.BENCHMARK_DATA = {
  "lastUpdate": 1798134033675,
  "repoUrl": "https://github.com/yume-ag/cwtch",
  "entries": {
    "Time": [
      {
        "commit": {
          "author": {
            "email": "nick@topos.org.uk",
            "name": "Nicholas Clarke",
            "username": "nc6"
          },
          "committer": {
            "email": "nick@topos.org.uk",
            "name": "Nicholas Clarke",
            "username": "nc6"
          },
          "distinct": true,
          "id": "8636593d3aabd48d76f081791711186a967879db",
          "message": "CI: build, test, smoke test, complexity guards and benchmark history\n\n* .github/workflows/ci.yml, on pushes to main and on pull requests:\n  - lean: lake build and lake test (leanprover/lean-action, with its\n    cache), the smoke test, and the complexity guards under a memory cap;\n  - nix: nix build and nix flake check;\n  - bench: bench/trend.sh with hyperfine, recorded on gh-pages by\n    github-action-benchmark on main (time, instructions, peak memory),\n    with a commit comment above a loose threshold; never fails the build.\n* bench/guards.sh: ratio guards (size n against 4n, linear limit x6) and\n  time guards for exponential cases. All pass in about 15 s; on the\n  release from before the performance work, 20 of 25 fail.\n* bench/trend.sh: the Conway workload (schema fetched from cuddle at a\n  pinned revision and hash) and the larger inputs, written in\n  github-action-benchmark's customSmallerIsBetter format.\n* scripts/smoke.sh: each command on example/ gives the right exit status.\n* flake: checks.default runs lake test; the dev shell has hyperfine and jq.\n* Docs: bench/README.md on the guards and the history; README and\n  docs/layout.md.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T17:37:10Z",
          "tree_id": "9975c23e4352514323e48e0913fe1ebdb684f514",
          "url": "https://github.com/yume-ag/cwtch/commit/8636593d3aabd48d76f081791711186a967879db"
        },
        "date": 1798134031819,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.2458,
            "range": "± 0.0125",
            "unit": "s",
            "extra": "min 0.2396, max 0.2742, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 1.0238,
            "range": "± 0.015",
            "unit": "s",
            "extra": "min 1.0107, max 1.0597, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0106,
            "range": "± 0.0007",
            "unit": "s",
            "extra": "min 0.0099, max 0.0124, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0106,
            "range": "± 0.0008",
            "unit": "s",
            "extra": "min 0.0104, max 0.013, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.2577,
            "range": "± 0.0064",
            "unit": "s",
            "extra": "min 0.256, max 0.277, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 1.1662,
            "range": "± 0.0116",
            "unit": "s",
            "extra": "min 1.1541, max 1.1847, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.2165,
            "range": "± 0.0047",
            "unit": "s",
            "extra": "min 0.2083, max 0.2251, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 0.7031,
            "range": "± 0.0095",
            "unit": "s",
            "extra": "min 0.6911, max 0.7202, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.6721,
            "range": "± 0.1102",
            "unit": "s",
            "extra": "min 0.4932, max 0.7845, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.1933,
            "range": "± 0.0038",
            "unit": "s",
            "extra": "min 0.1881, max 0.201, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.6472,
            "range": "± 0.0089",
            "unit": "s",
            "extra": "min 0.6307, max 0.6571, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.4635,
            "range": "± 0.0179",
            "unit": "s",
            "extra": "min 0.447, max 0.5052, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.0848,
            "range": "± 0.0025",
            "unit": "s",
            "extra": "min 0.0807, max 0.0895, 10 runs"
          }
        ]
      }
    ],
    "Peak memory": [
      {
        "commit": {
          "author": {
            "email": "nick@topos.org.uk",
            "name": "Nicholas Clarke",
            "username": "nc6"
          },
          "committer": {
            "email": "nick@topos.org.uk",
            "name": "Nicholas Clarke",
            "username": "nc6"
          },
          "distinct": true,
          "id": "8636593d3aabd48d76f081791711186a967879db",
          "message": "CI: build, test, smoke test, complexity guards and benchmark history\n\n* .github/workflows/ci.yml, on pushes to main and on pull requests:\n  - lean: lake build and lake test (leanprover/lean-action, with its\n    cache), the smoke test, and the complexity guards under a memory cap;\n  - nix: nix build and nix flake check;\n  - bench: bench/trend.sh with hyperfine, recorded on gh-pages by\n    github-action-benchmark on main (time, instructions, peak memory),\n    with a commit comment above a loose threshold; never fails the build.\n* bench/guards.sh: ratio guards (size n against 4n, linear limit x6) and\n  time guards for exponential cases. All pass in about 15 s; on the\n  release from before the performance work, 20 of 25 fail.\n* bench/trend.sh: the Conway workload (schema fetched from cuddle at a\n  pinned revision and hash) and the larger inputs, written in\n  github-action-benchmark's customSmallerIsBetter format.\n* scripts/smoke.sh: each command on example/ gives the right exit status.\n* flake: checks.default runs lake test; the dev shell has hyperfine and jq.\n* Docs: bench/README.md on the guards and the history; README and\n  docs/layout.md.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T17:37:10Z",
          "tree_id": "9975c23e4352514323e48e0913fe1ebdb684f514",
          "url": "https://github.com/yume-ag/cwtch/commit/8636593d3aabd48d76f081791711186a967879db"
        },
        "date": 1798134033411,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 20.5,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 20.2, max 20.5, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 18.4,
            "range": "± 0",
            "unit": "MB",
            "extra": "min 18.3, max 18.4, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 15.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 15.1, max 15.5, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 17.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 17.1, max 17.5, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 37.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 37.2, max 37.4, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 57.8,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 57.5, max 57.9, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 58.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.2, max 58.4, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 976.9,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 976.7, max 977, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 306.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306, max 306.3, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 72.9,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.7, max 73, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 423.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 423.1, max 423.3, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 16.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 16.2, max 16.3, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 30.1,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 29.9, max 30.2, 10 runs"
          }
        ]
      }
    ]
  }
}