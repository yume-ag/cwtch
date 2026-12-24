window.BENCHMARK_DATA = {
  "lastUpdate": 1798145920862,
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
      },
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
          "id": "7b908b4d2ea21f71146fad2b54c612934fec86c6",
          "message": "Decode CBOR by structural recursion on fuel, so the kernel can unfold it\n\nThe decoder's functions over items (Decode.item, items, pairs,\nitemsUntilBreak, pairsUntilBreak) recursed well-founded on (depth, count),\nwhich the kernel can't unfold, so decide +kernel got stuck on any\nvalidation that reached .cbor or .cborseq. They now recurse structurally\non one fuel argument that every call lowers; depth stays as the nesting\nlimit, and the break loops lose their separate counter.\n\ndecodeEncodedList gives 2 * length + 1 fuel (decodeFuel). The round trip\nproves every well-formed encoding is read within 2 * its length, and\nitem_inv holds for any fuel, so the fuel can only change the message for\ninput that isn't well-formed. DecodeBytes follows the same shape, and its\nagreement proof is now a mutual proof by recursion on fuel.\n\nTests: a decide +kernel proof of validity through .cbor and .cborseq\n(definite and indefinite arrays, a map, chunked text, a tag), a check\ndecided false, and a truncated item. No measurable runtime change (10M\nitems decode in 0.96 s against 0.93 s); guards and smoke tests pass.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T20:55:09Z",
          "tree_id": "ae98db36ceb771c39cc5feca681ebeeb121281fe",
          "url": "https://github.com/yume-ag/cwtch/commit/7b908b4d2ea21f71146fad2b54c612934fec86c6"
        },
        "date": 1798145918942,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.2229,
            "range": "± 0.0037",
            "unit": "s",
            "extra": "min 0.2164, max 0.2267, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 0.9574,
            "range": "± 0.0504",
            "unit": "s",
            "extra": "min 0.9105, max 1.0719, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0096,
            "range": "± 0.0006",
            "unit": "s",
            "extra": "min 0.0087, max 0.0113, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0097,
            "range": "± 0.0012",
            "unit": "s",
            "extra": "min 0.009, max 0.0123, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.2455,
            "range": "± 0.0136",
            "unit": "s",
            "extra": "min 0.2406, max 0.2834, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 1.1029,
            "range": "± 0.0256",
            "unit": "s",
            "extra": "min 1.073, max 1.1467, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.2047,
            "range": "± 0.0103",
            "unit": "s",
            "extra": "min 0.1898, max 0.2245, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 0.658,
            "range": "± 0.0428",
            "unit": "s",
            "extra": "min 0.6454, max 0.7914, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.6182,
            "range": "± 0.0274",
            "unit": "s",
            "extra": "min 0.5777, max 0.6849, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.1828,
            "range": "± 0.0045",
            "unit": "s",
            "extra": "min 0.1778, max 0.1921, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.5963,
            "range": "± 0.0152",
            "unit": "s",
            "extra": "min 0.5756, max 0.6235, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.4357,
            "range": "± 0.0052",
            "unit": "s",
            "extra": "min 0.43, max 0.4447, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.0717,
            "range": "± 0.0018",
            "unit": "s",
            "extra": "min 0.0709, max 0.0756, 10 runs"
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
      },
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
          "id": "7b908b4d2ea21f71146fad2b54c612934fec86c6",
          "message": "Decode CBOR by structural recursion on fuel, so the kernel can unfold it\n\nThe decoder's functions over items (Decode.item, items, pairs,\nitemsUntilBreak, pairsUntilBreak) recursed well-founded on (depth, count),\nwhich the kernel can't unfold, so decide +kernel got stuck on any\nvalidation that reached .cbor or .cborseq. They now recurse structurally\non one fuel argument that every call lowers; depth stays as the nesting\nlimit, and the break loops lose their separate counter.\n\ndecodeEncodedList gives 2 * length + 1 fuel (decodeFuel). The round trip\nproves every well-formed encoding is read within 2 * its length, and\nitem_inv holds for any fuel, so the fuel can only change the message for\ninput that isn't well-formed. DecodeBytes follows the same shape, and its\nagreement proof is now a mutual proof by recursion on fuel.\n\nTests: a decide +kernel proof of validity through .cbor and .cborseq\n(definite and indefinite arrays, a map, chunked text, a tag), a check\ndecided false, and a truncated item. No measurable runtime change (10M\nitems decode in 0.96 s against 0.93 s); guards and smoke tests pass.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T20:55:09Z",
          "tree_id": "ae98db36ceb771c39cc5feca681ebeeb121281fe",
          "url": "https://github.com/yume-ag/cwtch/commit/7b908b4d2ea21f71146fad2b54c612934fec86c6"
        },
        "date": 1798145920620,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 20.5,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 20.4, max 20.5, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 18.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 18.1, max 18.5, 10 runs"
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
            "range": "± 0.2",
            "unit": "MB",
            "extra": "min 17.1, max 17.5, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 37.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 37.2, max 37.5, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 57.8,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 57.7, max 58, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 58.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.1, max 58.3, 10 runs"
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
            "value": 306.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306.1, max 306.3, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 72.9,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.8, max 73, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 423.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 423, max 423.3, 10 runs"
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
            "value": 30.2,
            "range": "± 0",
            "unit": "MB",
            "extra": "min 30.1, max 30.3, 10 runs"
          }
        ]
      }
    ]
  }
}