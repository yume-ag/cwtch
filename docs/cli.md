# The `cwtch` command

## Commands

```
lake build cwtch          # builds .lake/build/bin/cwtch
cwtch check    SCHEMA...   # report every problem in a schema
cwtch format   SCHEMA...   # print a schema in a standard layout
cwtch rules    SCHEMA...   # list rules, their kinds, and whether each is usable
cwtch validate [--rule NAME] [--hex] [--annotate] [--format text|json]
                [--encoding PROFILE [--all-violations]] (--cbor DATA)...
                [--cbor-list FILE] [--max-input BYTES] SCHEMA...
cwtch generate [--rule NAME] [--count N] [--seed N] [--depth N] [--refused]
                [--invalid [--coverage]] [--encoding PROFILE]
                [--variants [(--cbor DATA)... [--cbor-list FILE] [--hex]
                  [--max-input BYTES]]]
                [--format text|json] [--out DIR] SCHEMA...
```

[`example/`](../example/) has small specs and CBOR files, valid and not, to try
these on; see [`example/README.md`](../example/README.md). `cwtch --help` lists
every option.

## `validate`

`validate` checks binary CBOR (or hex, with `--hex`; `-` reads standard
input) against a rule, by default the first. It needs only the rules that
rule uses, so it works even if other parts of the schema aren't supported.
Exit status is 0 for success; 1 for errors in a schema, invalid data, or data
not written as `--encoding` asks; and 2 for an input with no verdict: one that
couldn't be read, was larger than `--max-input`, or ran out of fuel. If
whatever reads the output stops early (`| head`), `cwtch` stops quietly
with status 141, as a program killed by SIGPIPE does. `cwtch --help` has
the details.

`validate` can check many inputs against the same schema, which is read
once: repeat `--cbor`, or name the inputs in a file, one per line, with
`--cbor-list` (`-` reads the list from standard input). An input that can't
be read is reported and the others are still checked.

### Large inputs

An input larger than `--max-input` bytes (16 MiB by default) isn't checked,
and has no verdict (exit status 2). Checking takes memory: about 100 bytes
for each byte of input when the data is many small items, about 260 to explain
why a long array doesn't match, and about 25 for long strings. At the default
limit that is at most about 1.6 GB to check and 4 GB to explain.
Running out of memory can't be caught, and ends `cwtch` with exit status 1,
the status for invalid data, so keep the limit within the memory available.

### JSON output

For other programs, `--format json` writes one JSON object per input, each on
its own line (JSON Lines):

```
{"file":"a.cbor","rule":"pairs","result":"valid"}
{"file":"b.cbor","rule":"pairs","result":"invalid","failure":{"path":"$[2]","reason":"left over: a repetition of (uint, tstr) stopped here, as this should be uint"}}
{"file":"c.cbor","rule":"pairs","result":"error","error":"it is not CBOR the validator can read: byte 2: the input ends in the middle of an item"}
```

`result` is `valid`, `invalid` or `encoding` (see below); `unknown` when
the validator ran out of fuel (deeply nested data may need more `--fuel`;
more never changes a verdict); or `error` when the input couldn't be read as
CBOR. The last two have no verdict. With `--annotate`, each object also has a
`tree`: the annotated data shown below, as nested objects with the fields
`label`, `value`, `key` (for a map member), `rules`, `ty`, `status` (`ok`,
`fail` or `unchecked`), `reason` and `children`.

### Checking how data is written

`--encoding PROFILE` also checks how the data is written (ADR 0010):
`preferred` (definite lengths, shortest arguments and floats; RFC 8949 §4.1),
`deterministic` (preferred, with map keys sorted bytewise and distinct;
§4.2.1), `canonical-7049` (RFC 7049 §3.9, keys shorter first), or rules
separated by commas (`definite-lengths,distinct-keys`). For valid data, the
CBOR the schema says a byte string holds (`.cbor`, `.cborseq`) is checked
too. Data written otherwise has result `encoding`: the first part that breaks
a rule, in diagnostic notation with RFC 8949's encoding indicators (`[_ ...]`
for an indefinite length, `0_0` for an argument written longer than needed),
and what the schema says of the data:

```
$ cwtch validate --encoding deterministic --cbor envelope-unsorted.cbor envelope.cddl
encoding: envelope-unsorted.cbor isn't written as deterministic requires
  in the CBOR in the byte string at $[0]#6.24, byte 0 of it, at $[0]#6.24<cbor>: the key 1 (entry 1) comes after 2, but sorts before it (bytewise key order)
  the part: {2: "hello", 1: 7}
  apart from that, it matches envelope
```

In JSON the object has `profile`, `encoding` (`rule`, `path`, `embedded`,
`offset`, `detail`, `part`) and `schema` (`valid`, `invalid` or `unknown`).
`--all-violations` lists every part that breaks a rule, not only the first
(in JSON, `violations`), and checks embedded CBOR even when the data itself
breaks a rule:

```
$ printf bf646e616d657f6141626461ff6361676519002aff \
    | cwtch validate --hex --encoding preferred --all-violations --cbor - person.cddl
encoding: - isn't written as preferred requires
  byte 0, at $: a map has an indefinite length (definite lengths)
  the part: {_ "name": (_ "A", "da"), "age": 42_1}
  and 2 more:
    byte 6, at $["name"]: a text string has an indefinite length (definite lengths)
    byte 17, at $["age"]: the integer 42 is written in 3 bytes, where 2 bytes would do (shortest arguments)
  apart from that, it matches person
```

So a data set can be sorted into data that is invalid, and data that is
valid but written in a way a consumer may refuse.

### When data doesn't match

When data doesn't match, `validate` says where and why, and shows the data
annotated with the rules and types its parts were matched against, pruned to
the parts that failed (`✓` matched, `✗` failed, `·` not checked):

```
invalid: tx.cbor does not match transaction
  at $[0][0][0][0]: expected 32 bytes, found 31

✗ $ […] (4 items) : transaction = [transaction_body, transaction_witness_set, …
  ✗ [0] {…} (3 entries) : transaction_body = {0: set<transaction_input>, …  ← the value for key 0 must be …
    ✗ [0] […] (1 item) : 0 => set = #6.258([* transaction_input]) / [* transaction_input]  ← …
      ✗ [0] […] (2 items) : transaction_input = [transaction_id: $hash32, index: uint]  ← …
        ✗ [0] h'00000000…' (31 bytes) : $hash32 = bstr .size 32  ← expected 32 bytes, found 31
        · … 1 not checked
    · … 2 not checked
  · … 3 not checked
```

`--annotate` shows all of the data, whether it matches or not. Each part's
`✓` or `✗` is the validator's own outcome for it, and an explanation comes
exactly when data is rejected (`explain_eq_none`); the reasons given are best
effort.

## `generate`

`generate` makes data that matches a rule, at random from a seed (the same
seed gives the same data). It builds each value the generative way, choosing
an alternative and a number of repetitions and then the parts, favouring
edges such as the ends of ranges and the points where an integer's encoding
gets longer. It keeps a value only if the validator accepts it
(`Cwtch/Generate.lean`), so every value it prints is valid. `--refused` also
shows the values that the generative reading of the schema allows but its
ordered choices and greedy repetitions don't, each with the reason:

```
$ cwtch generate --refused --count 1 a.cddl      # a = [* uint, uint]
cwtch: 0 valid (asked for 1: the rule may have fewer values, or need more --depth); 19 refused by the validator, 0 out of fuel, 0 attempts built nothing
refused: [667, 255, 18446744073709551615, 9564308153959284907]  (refused at $: the array ends after 4 items, but expected 1 more uint)
refused: [6073503041918755660]  (refused at $: the array ends after 1 item, but expected 1 more uint)
…
```

No value matches this rule, so every candidate is refused: 19 of them, of
which two are shown. The first line is the summary, on standard error.

Building is bounded: by `--depth`, which each step down the schema uses up,
and by `--steps`, for the whole of one value (default 20000), so a value
with very many parts may need more. When fewer values than asked for are
built, the summary says which ran out. Strings are at most 64 KiB, however
long a `.size` allows (a `.size` that asks for more builds nothing), and an
integer for `uint .size n` is at most 8 bytes, since a wider one can't be
written; `--invalid` likewise skips a string just too long for a `.size`
when that would be over 64 KiB.

`--format json` writes one object per value, with its hex and diagnostic
notation. `--out DIR` also writes each value to its own file.

### Writing in a profile

`--encoding PROFILE` writes each value in a profile, as for `validate`:
`deterministic` sorts map keys bytewise, `preferred` narrows floats to the
narrowest width that holds them (`Cwtch/CBOR/Write.lean`). A value is kept only
if, as written, it keeps the profile's rules and still gets its verdict.
That check matters, because map types pick members in the map's order
(ADR 0004): with `m = { 1*1 tstr => any, "x" => uint }`, `{"y": 2, "x": 1}`
matches but `{"x": 1, "y": 2}` doesn't, so sorting its keys loses the value.
In Conway, sorting never changed a verdict. With `--invalid`, a near miss
that repeats a key breaks a profile that wants distinct keys, such as
`deterministic`, so none of those is kept.

### Near misses

`generate --invalid` makes near misses: valid data with one thing changed
(`Cwtch/NearMiss.lean`). A valid value's derivation says what each part of
it matched, so it says where a change should make it fail: a number just
outside its range, text just too long, a literal one letter off, an item
too many, a required member removed, a key repeated, another tag. Each
changed value is validated again: one the validator still accepts is
dropped, and the rest are shown with the change and where the validator
says it fails.

```
$ cwtch generate --invalid --count 2 --seed 2 example/person.cddl
{"name": " pxJ3GiJ-q", "age": 112, …, 0: null}  (not-allowed at $; fails at $[0]: not allowed: …)
["tf8eMOXy", 12, …, 256, h'']  (kind at $; fails at $: expected {name: tstr, age: 0..150, …)
```

With `--coverage`, a table on standard error says, for each rule, part and
kind of change, how many changes were tried, kept and absorbed. A kind of
change that is always absorbed can show a part of a choice that decides
nothing:

```
$ cwtch generate --invalid --coverage --count 10 a.cddl    # a = 0..10 / uint
rule  part   change       offered  tried  kept  absorbed
-     a      kind         20       7      7     0
a     0..10  above-range  4        1      0     1         never kept
a     0..10  below-range  4        1      1     0
a     uint   kind         6        2      2     0
```

### Encoding variants

`generate --variants` writes valid data in other ways: preferred
serialization with one change to how one item is written, such as a longer
argument, an indefinite length, a string in chunks, a wider float, or two
map entries swapped (`Cwtch/CBOR/Variant.lean`, `Cwtch/Variants.lean`).
Each is labelled with the named profiles it meets. A change to how an item
is written keeps the data item (`Change.forget_at`), so the variant is valid
with no check. A wider float or swapped entries are checked again, since
swapping can change a map's picks. With `--encoding P` it makes encoding
near misses instead: valid data written in `P`, then changed to break exactly
one rule of `P`, which strict decoders should refuse:

```
$ cwtch generate --variants --encoding deterministic --count 2 --seed 3 example/person.cddl
{"age": 47, "Oovh": 1, "name": "F6K5n2h", "phones": [["mobile", (_ "😀中FI4T", "ku 9pz")], ["mobile", "LgNV_"]], "qEAsJiF": true}  (split into chunks at $["phones"][0][1]; breaks byte 42, at $["phones"][0][1]: a text string has an indefinite length (definite lengths))
{"": 926, "1": h'85', "age": 1, "name": "PwBXAFU", "rkjhJ59": (_ "H ")}  (indefinite length at $["rkjhJ59"]; breaks byte 35, at $["rkjhJ59"]: a text string has an indefinite length (definite lengths))
```

A key written another way has other bytes, so in a profile with a key order
it may also sort elsewhere; such a variant breaks two rules and is dropped.

With `--cbor` or `--cbor-list` (and `--hex` and `--max-input`, as for
`validate`), the variants are made from the data given instead of generated
values, each from the bytes as written: so each variant is one change away
from data known to be accepted, such as samples from a dataset. An input is
skipped, with a line on standard error, if it doesn't match the rule or, with
`--encoding P`, isn't written as `P` requires (in the CBOR its byte strings
hold too, as `validate --encoding` checks): then the variants would say
nothing about one change. Each variant says which input it came from (in
JSON, `file`). An input that can't be read, isn't CBOR or runs out of fuel has
no verdict, and makes the exit status 2.

```
$ cwtch generate --variants --count 3 --seed 1 --cbor person-valid.cbor --cbor person-bad-age.cbor person.cddl
cwtch: person-bad-age.cbor skipped: it doesn't match person
cwtch: 3 encoding variants, from 1 input (1 more skipped); 3 variants tried, 0 no longer valid
{"name": "Ada", "age": 36, "phones": [["work", "555-0100"]], "nickname": (_ "", "Countess")}  (split into chunks at $["nickname"] in person-valid.cbor; meets well-formed)
{"name": "Ada", "age"_0: 36, "phones": [["work", "555-0100"]], "nickname": "Countess"}  (longer argument at $<key "age"> in person-valid.cbor; meets well-formed)
{"name": (_ "Ada"), "age": 36, "phones": [["work", "555-0100"]], "nickname": "Countess"}  (indefinite length at $["name"] in person-valid.cbor; meets well-formed)
```

## `format`

`format` keeps comments before and after each rule and each group entry, and
moves comments from anywhere else (inside a type choice, say) to the nearest
of those places.
