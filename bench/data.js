window.BENCHMARK_DATA = {
  "lastUpdate": 1798156396004,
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
          "id": "754e3c50cdcdb8eb246397a2dbbfd35bfe46acbe",
          "message": "Tests: fail when a schema doesn't load, pin seeded output, guard against sorry, and halve the time\n\nTests that couldn't fail:\n- schema \"src\" \"rule\" (CwtchTest/Util.lean) now loads the schema while the\n  test compiles and is an error if it doesn't; before, an empty schema took\n  its place, so a guard could pass without checking anything. It replaces\n  the copies in Generate and NearMiss, and the fallback in Cli.\n- \"The same seed gives the same values\" compared a pure function with\n  itself. Generate and NearMiss now pin what seeds 3 and 4 give.\n- #check_axioms (Util) fails unless a theorem uses only propext,\n  Classical.choice and Quot.sound; CwtchTest/Axioms.lean runs it on\n  validate_sound, valid_iff_validate, matches_deterministic,\n  explain_eq_none, derive_outcome, meets_write and the decoder's round\n  trip and agreement theorems. It replaces two #print axioms checks.\n\nSpeed (all test modules one at a time: about 49 s before, 25 s now):\n- Explain: firstFailure takes fuel, and the loop test passes 64 instead of\n  running 2^20 down (5.4 s to 1.1 s).\n- CBOR: the float narrowing check covers every positive half with an\n  extreme exponent and every 37th half, not all 65,536 (4.6 s to 0.5 s).\n- NearMiss: the recursive schema's near misses are generated at most 6\n  deep, keeping all 40 cases; at full depth even 10 took 3.6 s (the\n  module now takes 3.2 s).\n- Generate: the out-of-steps test uses 2^9 integers and 2000 steps\n  rather than 2^12 and 200000 (4.7 s to 2.0 s).\n\nShared helpers: bytesOf, hexOf (Cli.hex), expect and bytesN replace the\nper-module copies; the escaped JSON in Cli.lean is in raw strings; CBOR.lean\nopens its namespace once.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T21:04:50Z",
          "tree_id": "b6a0f82b36e9462fbfb857fbc6b14e0707d263ba",
          "url": "https://github.com/yume-ag/cwtch/commit/754e3c50cdcdb8eb246397a2dbbfd35bfe46acbe"
        },
        "date": 1798146498509,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.4106,
            "range": "± 0.0032",
            "unit": "s",
            "extra": "min 0.4041, max 0.4138, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 1.9027,
            "range": "± 0.0273",
            "unit": "s",
            "extra": "min 1.8639, max 1.9487, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0143,
            "range": "± 0.0012",
            "unit": "s",
            "extra": "min 0.0126, max 0.0168, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0149,
            "range": "± 0.0013",
            "unit": "s",
            "extra": "min 0.013, max 0.0166, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.4198,
            "range": "± 0.005",
            "unit": "s",
            "extra": "min 0.4099, max 0.4266, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 1.994,
            "range": "± 0.0104",
            "unit": "s",
            "extra": "min 1.9692, max 2.0061, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.3237,
            "range": "± 0.0026",
            "unit": "s",
            "extra": "min 0.3191, max 0.3269, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 1.035,
            "range": "± 0.0201",
            "unit": "s",
            "extra": "min 1.0196, max 1.0916, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.6263,
            "range": "± 0.0135",
            "unit": "s",
            "extra": "min 0.6068, max 0.6456, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.3298,
            "range": "± 0.0086",
            "unit": "s",
            "extra": "min 0.323, max 0.3508, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 1.0312,
            "range": "± 0.0217",
            "unit": "s",
            "extra": "min 1.0145, max 1.0796, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.8386,
            "range": "± 0.0058",
            "unit": "s",
            "extra": "min 0.8234, max 0.8417, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.1109,
            "range": "± 0.0036",
            "unit": "s",
            "extra": "min 0.1089, max 0.1212, 10 runs"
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
          "id": "d90b914890d58e9ca7bb0074308b15708f6a3591",
          "message": "CLI failure output: fold repeated failures, quiet broken pipe, hex and break messages\n\n- A long run of parts that fail for the same reason shows the first three\n  and a \"… N more\" line (Annot.prune). An invalid array of 100,000 items\n  printed 100,004 lines (6.3 MB); now 9. --annotate still shows everything.\n- Output cut short by the reader (cwtch ... | head) ends quietly with\n  exit status 141, as SIGPIPE would, not \"uncaught exception: resource\n  vanished\". scripts/smoke.sh checks it.\n- --hex input says what is wrong: an odd number of digits (how many), or\n  which character at which byte isn't a hex digit, or that it isn't UTF-8.\n  (readHex in Cwtch/Load.lean; cborBytes now returns the reason.)\n- An indefinite-length map that ends after a key (bf01ff) says the last key\n  has no value, not \"a break with no indefinite-length item to end\". Both\n  decoders check for it; the round trip and their agreement are proved\n  again.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T21:30:27Z",
          "tree_id": "988003855df70656fdf0439142a753cef0124123",
          "url": "https://github.com/yume-ag/cwtch/commit/d90b914890d58e9ca7bb0074308b15708f6a3591"
        },
        "date": 1798148073808,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.3117,
            "range": "± 0.0042",
            "unit": "s",
            "extra": "min 0.3056, max 0.3203, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 1.3966,
            "range": "± 0.0086",
            "unit": "s",
            "extra": "min 1.388, max 1.4089, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0112,
            "range": "± 0.0006",
            "unit": "s",
            "extra": "min 0.0105, max 0.0125, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0116,
            "range": "± 0.001",
            "unit": "s",
            "extra": "min 0.0103, max 0.0139, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.3322,
            "range": "± 0.0069",
            "unit": "s",
            "extra": "min 0.3253, max 0.3426, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 1.5239,
            "range": "± 0.0075",
            "unit": "s",
            "extra": "min 1.5115, max 1.5365, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.2677,
            "range": "± 0.0071",
            "unit": "s",
            "extra": "min 0.2607, max 0.2858, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 0.8676,
            "range": "± 0.0072",
            "unit": "s",
            "extra": "min 0.8536, max 0.8745, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.6925,
            "range": "± 0.0465",
            "unit": "s",
            "extra": "min 0.6256, max 0.7603, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.2701,
            "range": "± 0.0027",
            "unit": "s",
            "extra": "min 0.2647, max 0.2739, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.7918,
            "range": "± 0.0072",
            "unit": "s",
            "extra": "min 0.7822, max 0.8046, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.5957,
            "range": "± 0.0068",
            "unit": "s",
            "extra": "min 0.5909, max 0.6112, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.0975,
            "range": "± 0.0007",
            "unit": "s",
            "extra": "min 0.0967, max 0.0991, 10 runs"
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
          "id": "96ea9367decb873f21d8362e1ad8d3128390f5cc",
          "message": "Build derivations in one pass: deriveTy, the validator returning derivations\n\nsound built a derivation from checkTy's outcome by running checkTy again on\neach part, so a derivation cost the data's size times its depth. deriveTy\n(with deriveArrG, deriveMapG and derivation-returning versions of the\nrepetition helpers, in Cwtch/Derive.lean) mirrors checkTy step for step and\nbuilds each node from the derivations its steps returned. deriveTy_fst\nproves it gives checkTy's outcome and runs out of fuel exactly when checkTy\ndoes. derive, deriveRoot and the new Matches.of (the derivation of an\naccepted value, for generation, near misses and --encoding) use it; sound\nstays as the soundness proof.\n\nMeasured:\n- validate --encoding preferred, 200 Conway transactions: 1.53 s -> 0.10 s\n- .cbor nested 1000 deep, --encoding deterministic: 4.5 s -> 0.11 s\n- --annotate on arrays nested 800 deep: 0.50 s -> 0.03 s\n- --annotate, 200 Conway transactions: 1.98 s -> 0.37 s\n\nThe strict nested .cbor guard is now ratio x24 at 250 (was x120 at 100):\nwhat is left grows as n^2, as plain validation does, from copying each\nlevel's bytes. Annotating PEG backtracking (pegnest) is still exponential:\nthe derivation holds every rejected alternative (ADR 0009 note).\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T21:53:59Z",
          "tree_id": "3a66a87162269e7b2c6a7b9b6a490573746be433",
          "url": "https://github.com/yume-ag/cwtch/commit/96ea9367decb873f21d8362e1ad8d3128390f5cc"
        },
        "date": 1798149436013,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.4177,
            "range": "± 0.0096",
            "unit": "s",
            "extra": "min 0.4081, max 0.4385, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 0.1057,
            "range": "± 0.0069",
            "unit": "s",
            "extra": "min 0.1043, max 0.1274, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0141,
            "range": "± 0.0009",
            "unit": "s",
            "extra": "min 0.0126, max 0.0151, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0138,
            "range": "± 0.001",
            "unit": "s",
            "extra": "min 0.0126, max 0.0157, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.4293,
            "range": "± 0.0119",
            "unit": "s",
            "extra": "min 0.4154, max 0.4459, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 0.7179,
            "range": "± 0.0041",
            "unit": "s",
            "extra": "min 0.7102, max 0.7223, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.3266,
            "range": "± 0.0021",
            "unit": "s",
            "extra": "min 0.3226, max 0.3288, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 1.0283,
            "range": "± 0.0044",
            "unit": "s",
            "extra": "min 1.021, max 1.037, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.6777,
            "range": "± 0.0242",
            "unit": "s",
            "extra": "min 0.6506, max 0.7054, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.3494,
            "range": "± 0.0042",
            "unit": "s",
            "extra": "min 0.3409, max 0.3526, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.9708,
            "range": "± 0.0061",
            "unit": "s",
            "extra": "min 0.9619, max 0.98, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.8487,
            "range": "± 0.019",
            "unit": "s",
            "extra": "min 0.8233, max 0.892, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.1099,
            "range": "± 0.0016",
            "unit": "s",
            "extra": "min 0.1085, max 0.1134, 10 runs"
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
          "id": "02f8ee6e0078688b5ca11f011686a74b87d0b02b",
          "message": "Build the rule index once per schema, not once per item\n\nSchema gains an index field (ruleIndex rules) with index_eq, which holds by\nrfl wherever a schema is made with the default. checkTyFast and checkTyMemo\nread the stored index; Schema.index_get goes through index_eq. recNames uses\nruleIndex too.\n\nAbout 3% fewer instructions per item on Conway transactions (3.38 M to 3.28 M).\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T22:47:25Z",
          "tree_id": "b97d5c0ecb856246b8a9eb37830deffc8898d83d",
          "url": "https://github.com/yume-ag/cwtch/commit/02f8ee6e0078688b5ca11f011686a74b87d0b02b"
        },
        "date": 1798152618613,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.3028,
            "range": "± 0.0169",
            "unit": "s",
            "extra": "min 0.2947, max 0.3528, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 0.0789,
            "range": "± 0.005",
            "unit": "s",
            "extra": "min 0.0774, max 0.0935, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0114,
            "range": "± 0.0004",
            "unit": "s",
            "extra": "min 0.011, max 0.0122, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0111,
            "range": "± 0.0006",
            "unit": "s",
            "extra": "min 0.0099, max 0.012, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.2743,
            "range": "± 0.0073",
            "unit": "s",
            "extra": "min 0.2632, max 0.2856, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 0.5496,
            "range": "± 0.0061",
            "unit": "s",
            "extra": "min 0.5407, max 0.561, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.2333,
            "range": "± 0.0044",
            "unit": "s",
            "extra": "min 0.2291, max 0.2419, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 0.8635,
            "range": "± 0.0135",
            "unit": "s",
            "extra": "min 0.8553, max 0.891, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.648,
            "range": "± 0.0266",
            "unit": "s",
            "extra": "min 0.5884, max 0.6803, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.2693,
            "range": "± 0.004",
            "unit": "s",
            "extra": "min 0.2599, max 0.2706, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.7629,
            "range": "± 0.0081",
            "unit": "s",
            "extra": "min 0.7471, max 0.775, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.6018,
            "range": "± 0.0083",
            "unit": "s",
            "extra": "min 0.5964, max 0.6199, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.0979,
            "range": "± 0.0011",
            "unit": "s",
            "extra": "min 0.0966, max 0.1005, 10 runs"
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
          "id": "2b6177bc37fb3ae381626f8a798332fe362428a1",
          "message": "Tests: rebuild when example/ changes; smoke-test --rule, --cbor-list, --out, --all-violations\n\nCwtchTest/Cli.lean and Examples.lean read example/ in #eval, but Lake didn't\nknow, so with a cached .lake (as in CI) a changed example could pass without\nthose tests running again. example/'s .cddl, .cbor and .hex files are now an\ninput_dir the tests need.\n\nsmoke.sh covers the options nothing exercised: --rule (and that it changes\nthe verdict), --hex from standard input, --all-violations, --cbor-list alone\nand with --cbor (the status is the worst), and generate --out (three files,\neach valid).\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T23:18:05Z",
          "tree_id": "a553390a4bd6a3eb13cae4c12b589180e46e72c8",
          "url": "https://github.com/yume-ag/cwtch/commit/2b6177bc37fb3ae381626f8a798332fe362428a1"
        },
        "date": 1798154459569,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.2935,
            "range": "± 0.0054",
            "unit": "s",
            "extra": "min 0.2897, max 0.3045, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 0.0837,
            "range": "± 0.0035",
            "unit": "s",
            "extra": "min 0.0805, max 0.0898, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0112,
            "range": "± 0.0008",
            "unit": "s",
            "extra": "min 0.0107, max 0.0127, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.0101,
            "range": "± 0.0009",
            "unit": "s",
            "extra": "min 0.0095, max 0.0119, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.2662,
            "range": "± 0.0047",
            "unit": "s",
            "extra": "min 0.2627, max 0.2752, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 0.5454,
            "range": "± 0.0045",
            "unit": "s",
            "extra": "min 0.5372, max 0.5541, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.2337,
            "range": "± 0.0044",
            "unit": "s",
            "extra": "min 0.2268, max 0.2408, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 0.8502,
            "range": "± 0.0099",
            "unit": "s",
            "extra": "min 0.8406, max 0.8728, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.5509,
            "range": "± 0.0185",
            "unit": "s",
            "extra": "min 0.5408, max 0.6035, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.26,
            "range": "± 0.0034",
            "unit": "s",
            "extra": "min 0.256, max 0.2661, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.7644,
            "range": "± 0.0148",
            "unit": "s",
            "extra": "min 0.7464, max 0.8032, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.5909,
            "range": "± 0.0081",
            "unit": "s",
            "extra": "min 0.5784, max 0.5994, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.0972,
            "range": "± 0.0009",
            "unit": "s",
            "extra": "min 0.0951, max 0.099, 10 runs"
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
          "id": "a0c319d68ade4d5f8f0516d122213b65cc59321b",
          "message": "generate --variants from data given (--cbor, --cbor-list)\n\nVariants of data given are made from its bytes as written, so each is one\nchange away from data known to be accepted, such as dataset samples.\n\n- Variants.given makes a base from given data: the validator must accept it\n  and, with --encoding P, it must keep P's rules, in embedded CBOR too, as\n  validate --encoding checks. Otherwise it says why (Unusable).\n- Variants.ofBases is the shared part, taking turns over bases; variants\n  builds its bases and calls it, so seeded output is unchanged. Base and\n  Case carry source, the base's place.\n- generate takes --cbor, --cbor-list, --hex and --max-input, with\n  --variants only. Skipped inputs get a line on standard error; one with no\n  verdict (unreadable, not CBOR, out of fuel) makes the exit status 2.\n  Each variant names its input (text: in PATH; JSON: file). readInput is\n  factored out of checkInput.\n- Tests: given's verdicts, bases taking turns, every variant one change from\n  the bytes given; smoke lines; docs/cli.md section with an example.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T23:50:19Z",
          "tree_id": "6585e5b18c50f6f938a5ee2d88fd389ebc88184e",
          "url": "https://github.com/yume-ag/cwtch/commit/a0c319d68ade4d5f8f0516d122213b65cc59321b"
        },
        "date": 1798156393544,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 0.3017,
            "range": "± 0.0036",
            "unit": "s",
            "extra": "min 0.2938, max 0.3069, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 0.079,
            "range": "± 0.0028",
            "unit": "s",
            "extra": "min 0.0777, max 0.0861, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 0.0111,
            "range": "± 0.0009",
            "unit": "s",
            "extra": "min 0.0104, max 0.0131, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 0.011,
            "range": "± 0.0004",
            "unit": "s",
            "extra": "min 0.0103, max 0.0117, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 0.2738,
            "range": "± 0.0114",
            "unit": "s",
            "extra": "min 0.2659, max 0.3053, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 0.5465,
            "range": "± 0.0044",
            "unit": "s",
            "extra": "min 0.5391, max 0.5533, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 0.2372,
            "range": "± 0.0026",
            "unit": "s",
            "extra": "min 0.2333, max 0.2407, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 0.8598,
            "range": "± 0.0102",
            "unit": "s",
            "extra": "min 0.8507, max 0.88, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 0.5993,
            "range": "± 0.0154",
            "unit": "s",
            "extra": "min 0.5892, max 0.6406, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 0.2733,
            "range": "± 0.0061",
            "unit": "s",
            "extra": "min 0.2719, max 0.2907, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 0.7692,
            "range": "± 0.0072",
            "unit": "s",
            "extra": "min 0.7632, max 0.786, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 0.6147,
            "range": "± 0.0161",
            "unit": "s",
            "extra": "min 0.5914, max 0.6358, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 0.0983,
            "range": "± 0.0024",
            "unit": "s",
            "extra": "min 0.0966, max 0.1052, 10 runs"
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
          "id": "754e3c50cdcdb8eb246397a2dbbfd35bfe46acbe",
          "message": "Tests: fail when a schema doesn't load, pin seeded output, guard against sorry, and halve the time\n\nTests that couldn't fail:\n- schema \"src\" \"rule\" (CwtchTest/Util.lean) now loads the schema while the\n  test compiles and is an error if it doesn't; before, an empty schema took\n  its place, so a guard could pass without checking anything. It replaces\n  the copies in Generate and NearMiss, and the fallback in Cli.\n- \"The same seed gives the same values\" compared a pure function with\n  itself. Generate and NearMiss now pin what seeds 3 and 4 give.\n- #check_axioms (Util) fails unless a theorem uses only propext,\n  Classical.choice and Quot.sound; CwtchTest/Axioms.lean runs it on\n  validate_sound, valid_iff_validate, matches_deterministic,\n  explain_eq_none, derive_outcome, meets_write and the decoder's round\n  trip and agreement theorems. It replaces two #print axioms checks.\n\nSpeed (all test modules one at a time: about 49 s before, 25 s now):\n- Explain: firstFailure takes fuel, and the loop test passes 64 instead of\n  running 2^20 down (5.4 s to 1.1 s).\n- CBOR: the float narrowing check covers every positive half with an\n  extreme exponent and every 37th half, not all 65,536 (4.6 s to 0.5 s).\n- NearMiss: the recursive schema's near misses are generated at most 6\n  deep, keeping all 40 cases; at full depth even 10 took 3.6 s (the\n  module now takes 3.2 s).\n- Generate: the out-of-steps test uses 2^9 integers and 2000 steps\n  rather than 2^12 and 200000 (4.7 s to 2.0 s).\n\nShared helpers: bytesOf, hexOf (Cli.hex), expect and bytesN replace the\nper-module copies; the escaped JSON in Cli.lean is in raw strings; CBOR.lean\nopens its namespace once.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T21:04:50Z",
          "tree_id": "b6a0f82b36e9462fbfb857fbc6b14e0707d263ba",
          "url": "https://github.com/yume-ag/cwtch/commit/754e3c50cdcdb8eb246397a2dbbfd35bfe46acbe"
        },
        "date": 1798146500631,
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
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 18.1, max 18.5, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 15.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 15.2, max 15.4, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 17.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 17.2, max 17.5, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 37.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 37.1, max 37.4, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 58.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.2, max 58.4, 10 runs"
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
            "extra": "min 976.8, max 977.1, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 306.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306.1, max 306.4, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 73,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.8, max 73.1, 10 runs"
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
            "extra": "min 16.2, max 16.4, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 30.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 30.1, max 30.3, 10 runs"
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
          "id": "d90b914890d58e9ca7bb0074308b15708f6a3591",
          "message": "CLI failure output: fold repeated failures, quiet broken pipe, hex and break messages\n\n- A long run of parts that fail for the same reason shows the first three\n  and a \"… N more\" line (Annot.prune). An invalid array of 100,000 items\n  printed 100,004 lines (6.3 MB); now 9. --annotate still shows everything.\n- Output cut short by the reader (cwtch ... | head) ends quietly with\n  exit status 141, as SIGPIPE would, not \"uncaught exception: resource\n  vanished\". scripts/smoke.sh checks it.\n- --hex input says what is wrong: an odd number of digits (how many), or\n  which character at which byte isn't a hex digit, or that it isn't UTF-8.\n  (readHex in Cwtch/Load.lean; cborBytes now returns the reason.)\n- An indefinite-length map that ends after a key (bf01ff) says the last key\n  has no value, not \"a break with no indefinite-length item to end\". Both\n  decoders check for it; the round trip and their agreement are proved\n  again.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T21:30:27Z",
          "tree_id": "988003855df70656fdf0439142a753cef0124123",
          "url": "https://github.com/yume-ag/cwtch/commit/d90b914890d58e9ca7bb0074308b15708f6a3591"
        },
        "date": 1798148075754,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 20.5,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 20.4, max 20.6, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 18.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 18.2, max 18.5, 10 runs"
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
            "extra": "min 17.1, max 17.6, 10 runs"
          },
          {
            "name": "conway: generate 200 transactions",
            "value": 37.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 37.1, max 37.5, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 57.8,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 57.6, max 57.8, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 58.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.1, max 58.4, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 976.8,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 976.7, max 977, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 306.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306.2, max 306.4, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 73,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.9, max 73.1, 10 runs"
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
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 30, max 30.3, 10 runs"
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
          "id": "96ea9367decb873f21d8362e1ad8d3128390f5cc",
          "message": "Build derivations in one pass: deriveTy, the validator returning derivations\n\nsound built a derivation from checkTy's outcome by running checkTy again on\neach part, so a derivation cost the data's size times its depth. deriveTy\n(with deriveArrG, deriveMapG and derivation-returning versions of the\nrepetition helpers, in Cwtch/Derive.lean) mirrors checkTy step for step and\nbuilds each node from the derivations its steps returned. deriveTy_fst\nproves it gives checkTy's outcome and runs out of fuel exactly when checkTy\ndoes. derive, deriveRoot and the new Matches.of (the derivation of an\naccepted value, for generation, near misses and --encoding) use it; sound\nstays as the soundness proof.\n\nMeasured:\n- validate --encoding preferred, 200 Conway transactions: 1.53 s -> 0.10 s\n- .cbor nested 1000 deep, --encoding deterministic: 4.5 s -> 0.11 s\n- --annotate on arrays nested 800 deep: 0.50 s -> 0.03 s\n- --annotate, 200 Conway transactions: 1.98 s -> 0.37 s\n\nThe strict nested .cbor guard is now ratio x24 at 250 (was x120 at 100):\nwhat is left grows as n^2, as plain validation does, from copying each\nlevel's bytes. Annotating PEG backtracking (pegnest) is still exponential:\nthe derivation holds every rejected alternative (ADR 0009 note).\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T21:53:59Z",
          "tree_id": "3a66a87162269e7b2c6a7b9b6a490573746be433",
          "url": "https://github.com/yume-ag/cwtch/commit/96ea9367decb873f21d8362e1ad8d3128390f5cc"
        },
        "date": 1798149437654,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 20.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 20.3, max 20.6, 10 runs"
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
            "value": 15.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 15.1, max 15.6, 10 runs"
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
            "value": 37.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 37.1, max 37.4, 10 runs"
          },
          {
            "name": "conway: generate 100 near misses",
            "value": 58.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.2, max 58.4, 10 runs"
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
            "extra": "min 976.8, max 977, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 306.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306.2, max 306.4, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 72.9,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.8, max 73.1, 10 runs"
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
            "extra": "min 16.1, max 16.4, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 30.1,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 29.9, max 30.3, 10 runs"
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
          "id": "02f8ee6e0078688b5ca11f011686a74b87d0b02b",
          "message": "Build the rule index once per schema, not once per item\n\nSchema gains an index field (ruleIndex rules) with index_eq, which holds by\nrfl wherever a schema is made with the default. checkTyFast and checkTyMemo\nread the stored index; Schema.index_get goes through index_eq. recNames uses\nruleIndex too.\n\nAbout 3% fewer instructions per item on Conway transactions (3.38 M to 3.28 M).\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T22:47:25Z",
          "tree_id": "b97d5c0ecb856246b8a9eb37830deffc8898d83d",
          "url": "https://github.com/yume-ag/cwtch/commit/02f8ee6e0078688b5ca11f011686a74b87d0b02b"
        },
        "date": 1798152620770,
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
            "value": 18.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 18.3, max 18.5, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 15.4,
            "range": "± 0.2",
            "unit": "MB",
            "extra": "min 15, max 15.5, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 17.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 17.2, max 17.5, 10 runs"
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
            "value": 58.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.1, max 58.4, 10 runs"
          },
          {
            "name": "conway: generate 50 block variants",
            "value": 58.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.1, max 58.4, 10 runs"
          },
          {
            "name": "decode 10M items, any",
            "value": 976.8,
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
            "value": 16.2,
            "range": "± 0",
            "unit": "MB",
            "extra": "min 16.2, max 16.3, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 30.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 30.1, max 30.3, 10 runs"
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
          "id": "2b6177bc37fb3ae381626f8a798332fe362428a1",
          "message": "Tests: rebuild when example/ changes; smoke-test --rule, --cbor-list, --out, --all-violations\n\nCwtchTest/Cli.lean and Examples.lean read example/ in #eval, but Lake didn't\nknow, so with a cached .lake (as in CI) a changed example could pass without\nthose tests running again. example/'s .cddl, .cbor and .hex files are now an\ninput_dir the tests need.\n\nsmoke.sh covers the options nothing exercised: --rule (and that it changes\nthe verdict), --hex from standard input, --all-violations, --cbor-list alone\nand with --cbor (the status is the worst), and generate --out (three files,\neach valid).\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T23:18:05Z",
          "tree_id": "a553390a4bd6a3eb13cae4c12b589180e46e72c8",
          "url": "https://github.com/yume-ag/cwtch/commit/2b6177bc37fb3ae381626f8a798332fe362428a1"
        },
        "date": 1798154461379,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 20.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 20.3, max 20.6, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 18.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 18.2, max 18.5, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 15.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 15.2, max 15.4, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 17.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 17.2, max 17.6, 10 runs"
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
            "value": 58.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 58.2, max 58.4, 10 runs"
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
            "extra": "min 976.6, max 977, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 306.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306.1, max 306.4, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 73,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.8, max 73.1, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 423.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 423, max 423.4, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 16.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 16.1, max 16.3, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 30.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 30.1, max 30.3, 10 runs"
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
          "id": "a0c319d68ade4d5f8f0516d122213b65cc59321b",
          "message": "generate --variants from data given (--cbor, --cbor-list)\n\nVariants of data given are made from its bytes as written, so each is one\nchange away from data known to be accepted, such as dataset samples.\n\n- Variants.given makes a base from given data: the validator must accept it\n  and, with --encoding P, it must keep P's rules, in embedded CBOR too, as\n  validate --encoding checks. Otherwise it says why (Unusable).\n- Variants.ofBases is the shared part, taking turns over bases; variants\n  builds its bases and calls it, so seeded output is unchanged. Base and\n  Case carry source, the base's place.\n- generate takes --cbor, --cbor-list, --hex and --max-input, with\n  --variants only. Skipped inputs get a line on standard error; one with no\n  verdict (unreadable, not CBOR, out of fuel) makes the exit status 2.\n  Each variant names its input (text: in PATH; JSON: file). readInput is\n  factored out of checkInput.\n- Tests: given's verdicts, bases taking turns, every variant one change from\n  the bytes given; smoke lines; docs/cli.md section with an example.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
          "timestamp": "2026-12-24T23:50:19Z",
          "tree_id": "6585e5b18c50f6f938a5ee2d88fd389ebc88184e",
          "url": "https://github.com/yume-ag/cwtch/commit/a0c319d68ade4d5f8f0516d122213b65cc59321b"
        },
        "date": 1798156395600,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "conway: validate 2000 transactions",
            "value": 20.5,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 20.4, max 20.6, 10 runs"
          },
          {
            "name": "conway: validate 200 transactions, --encoding preferred",
            "value": 18.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 18.2, max 18.4, 10 runs"
          },
          {
            "name": "conway: check",
            "value": 15.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 15.1, max 15.4, 10 runs"
          },
          {
            "name": "conway: format",
            "value": 17.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 17.2, max 17.6, 10 runs"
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
            "value": 58.3,
            "range": "± 0",
            "unit": "MB",
            "extra": "min 58.2, max 58.3, 10 runs"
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
            "value": 977,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 976.9, max 977.1, 10 runs"
          },
          {
            "name": "map of 1M keys, any",
            "value": 306.4,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 306.2, max 306.4, 10 runs"
          },
          {
            "name": "regex over 300k strings",
            "value": 73,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 72.7, max 73.1, 10 runs"
          },
          {
            "name": "recursive schema, 3M items (ADR 0012)",
            "value": 423.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 423, max 423.4, 10 runs"
          },
          {
            "name": "embedded alternatives, 18 deep (known limit)",
            "value": 16.3,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 16.2, max 16.4, 10 runs"
          },
          {
            "name": "parse a 30k-entry line",
            "value": 30.2,
            "range": "± 0.1",
            "unit": "MB",
            "extra": "min 30.1, max 30.4, 10 runs"
          }
        ]
      }
    ]
  }
}