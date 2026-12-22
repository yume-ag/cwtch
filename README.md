# cwtch

CDDL ([RFC 8610](https://www.rfc-editor.org/rfc/rfc8610)) in Lean 4: a
formal meaning for schemas that follows RFC 8610's PEG semantics, a
validator proved sound and complete against that meaning,
CDDL notation embedded in Lean source, a reader for ordinary `.cddl` files,
and a command-line tool.

This is an early spike that explores what a Lean take on
[cuddle](https://github.com/IntersectMBO/cuddle) could offer. The reader
accepts the whole RFC 8610 grammar, but the validator covers a core fragment
of CDDL, not the whole language.

```lean
import Cwtch
open Cwtch

cddl tx where
  transaction_input = [transaction_id : hash32, index : uint]
  hash32 = bytes .size 32

#guard validate tx (.array [.bytes (List.replicate 32 0), 0])

-- A successful check becomes a proof against the semantics.
example : Valid tx (.array [.bytes (List.replicate 32 0), 0]) :=
  validate_sound (fuel := 8) (by decide +kernel)
```

## What is here

| File | Contents |
| --- | --- |
| `Cwtch/CBOR.lean` | CBOR data items (the data model, not the encoding) |
| `Cwtch/CBOR/Encode.lean` | An encoder to the binary encoding (preferred serialization): `encode v = serialize (preferred v)` |
| `Cwtch/CBOR/DecodeList.lean` | A decoder from the binary encoding, on a list of bytes: the definition the round-trip proofs are about |
| `Cwtch/CBOR/DecodeBytes.lean` | The same decoder on a byte array, with no recursion over long arrays, maps or chunked strings; swapped in by `@[csimp]`, proved equal (ADR 0003) |
| `Cwtch/CBOR/Decode.lean` | Decoding, keeping how each item was written (`decodeEncoded`) or not (`decode`) |
| `Cwtch/CBOR/Diag.lean` | Diagnostic notation (RFC 8949 §8) for data items, and for encoded items with the encoding indicators of RFC 8610 Appendix G |
| `Cwtch/CBOR/RoundTrip.lean` | The decoder reads exactly the encodings: every well-formed `Encoded` is read back as itself, and what is read is written back as the bytes it came from; hence `decode (encodeBytes v) = .ok v` |
| `Cwtch/CBOR/Encoded.lean` | Encodings as data (ADR 0010): every choice an encoder makes; `forget`, `serialize`, and `writeWith`, the encoding every writer chooses (definite lengths, shortest arguments, keys sorted and floats narrowed on request), of which `preferred` is the one that keeps the data item |
| `Cwtch/CBOR/Profile.lean` | Encoding profiles (ADR 0010): rules on `Encoded` (definite lengths, shortest arguments and floats, key order, distinct keys), the named profiles well-formed, preferred, deterministic and canonical-7049, and `violations`, every part that breaks one with its offset and path, proved empty exactly when `meets` holds |
| `Cwtch/CBOR/Write.lean` | Writing data in a profile, as `writeWith` with its key order and float rule: map entries sorted, floats narrowed; what is written keeps every rule but distinct keys (`meets_write`) |
| `Cwtch/CBOR/Variant.lean` | Encoding variants: one change to how one item is written; changes to arguments, lengths and chunks keep the data item (`Change.forget_at`) |
| `Cwtch/Strict.lean` | Strict decoding for `validate --encoding`: the data's encoding, and that of the CBOR its byte strings hold under `.cbor` and `.cborseq` |
| `Cwtch/Ast.lean` | The core CDDL fragment: types, groups, occurrence indicators, rules; the rules on a cycle of references, found once per schema |
| `Cwtch/Semantics.lean` | `Matches S t v b`: matching `v` against `t` gives `b`, with greedy repetition, ordered choice, map picks and cuts (ADR 0004); `Valid`, which also requires distinct keys in every map (ADR 0011) |
| `Cwtch/Validator/Basic.lean` | An executable checker, with fuel, and a faster one proved equal (lengths carried with lists, rules in a hash map); faster array and map helpers are swapped in by `@[csimp]` (ADR 0003) |
| `Cwtch/Validator/Monotone.lean` | More fuel never changes an outcome the checker reached (`checkTy_le`) |
| `Cwtch/Validator/Memo.lean` | A checker that remembers, per data item, checks of types that reach a recursive rule; proved equal to the reference and swapped in by `@[csimp]` (ADR 0012) |
| `Cwtch/Validator.lean` | `validate` and `checkRoot`, the entry points, compiled to run the remembering checker |
| `Cwtch/Soundness.lean` | `validate_sound : validate S v fuel = true → Valid S v`, with no `sorry` |
| `Cwtch/Completeness.lean` | `valid_iff_validate : Valid S v ↔ ∃ fuel, validate S v fuel = true`, and determinism; so what the validator refuses is not valid (`not_valid_of_refused`) |
| `Cwtch/Derivation.lean` | Reading derivations: the alternatives a choice tried, what a repetition or a map pick took; paths into a value; the sites of a valid value, each part with what it matched |
| `Cwtch/Explain.lean` | Data annotated with the rules it matched, and why parts fail (`annotate`, `explain`) |
| `Cwtch/Generate.lean` | Generating data for a rule from a seed; kept values come with a derivation |
| `Cwtch/NearMiss.lean` | Near misses: valid data with one change, aimed by its derivation; kept values are proved not valid |
| `Cwtch/Variants.lean` | Encoding variants of valid values, labelled with the profiles they meet, and encoding near misses that break one rule of a profile |
| `Cwtch/Json.lean` | JSON output for other programs, without the `Lean` package |
| `Cwtch/Check.lean` | Checking the bytes of one input as `cwtch validate` does (`checkBytes`): decode, validate, check the encoding, explain; the outcome as text or JSON |
| `Cwtch/Surface.lean` | CDDL as written: the syntax tree of the full RFC 8610 grammar, with positions and comments |
| `Cwtch/Parse.lean` | A parser from CDDL text to that tree |
| `Cwtch/Format.lean` | A printer from that tree back to CDDL text |
| `Cwtch/Resolve.lean` | Lowering from that tree to the core, reporting what the core can't express yet |
| `Cwtch/Resolve/Extern.lean` | What the resolver knows of rules defined elsewhere, such as in other `cddl` blocks; it imports nothing, so `Syntax/Env.lean` can record them |
| `Cwtch/Syntax.lean` | The `cddl name where ...` and `cddl_schema` commands |
| `Cwtch/Syntax/Elab.lean` | What `cddl` blocks and `cddl_file` share: from parsed rules to Lean constants |
| `Cwtch/Syntax/File.lean` | The `cddl_file` command, which reads a `.cddl` file while Lean compiles |
| `Cwtch/Syntax/Env.lean` | The record of rules defined so far, which lets blocks refer to each other |
| `Cwtch/Cli.lean`, `Main.lean` | The `cwtch` command: options, reading files, printing |
| `bench/` | Inputs that once made cwtch slow or crash, with the times before and after; `lake exe bench-gen` writes the large ones (`bench/README.md`) |
| `CwtchTest/Crypto.lean` | Crypto rules and generic helpers (`set<a>`, ...), as a module of their own |
| `CwtchTest/Conway.lean` | A slice of the Conway ledger CDDL that imports them, with positive and negative examples |
| `CwtchTest/Errors.lean` | Schema mistakes that are reported as compile errors |
| `CwtchTest/File.lean` | Schemas read from `CwtchTest/cddl/*.cddl` |
| `CwtchTest/Parse.lean` | Parsing, formatting, diagnostics and decoding |
| `CwtchTest/Blocks.lean` | RFC 8610 syntax in `cddl` blocks |
| `CwtchTest/CBOR.lean` | Encoding, against RFC 8949 Appendix A |
| `CwtchTest/Rfc/` | Conformance with RFC 8610 (as updated by RFC 9682), one module per area; a known gap would be marked `#xfail` (none at present) |
| `CwtchTest/Explain.lean` | Annotations and explanations for each kind of failure |
| `CwtchTest/Examples.lean` | The verdicts on the files in `example/` |
| `example/` | Example CDDL specs and CBOR files for trying the `cwtch` command |

See `docs/adr/` for the reasoning behind the larger decisions.

## Covered so far

* Types: prelude types (`uint`, `nint`, `int`, `tstr`, `bstr`, `bool`, `null`,
  `float16` … `float64`, `number`, ...), integer, float, text and byte string
  literals, ranges of integers or floats (bounds can name integer rules), `/`,
  arrays, maps, `#6.n(t)` and `#6(t)` tags, choices from groups (`&`), and the control
  operators `.size`, `.bits`, `.regexp`, `.cbor`, `.cborseq`, `.and`,
  `.within`, `.lt`, `.le`, `.gt`, `.ge`, `.eq`, `.ne` and `.default`.
* Floats: `float16` … `float64` (`#7.25` … `#7.27`) are the values a float of
  that width can hold, however they are encoded; a float literal stands for
  the double nearest to it, and numbers are compared exactly (ADR 0005).
* `.regexp`: XSD regular expressions, with Unicode categories and blocks
  (`\p{Lu}`, `\p{IsBasicLatin}`), `\d` and `\w` over all of Unicode, XML name
  characters (`\i`, `\c`) and class subtraction (`[a-z-[aeiou]]`). The tables
  in `Cwtch/Unicode.lean` are generated from the Unicode Character Database
  (ADR 0007). Repetition counts go up to 1000, and a pattern may expand to at
  most 10000 NFA states (`(a{1000}){1000}` would need a million).
* Groups: sequences, `//`, `?`, `*`, `+`, `n*m` (on entries and on groups),
  bareword and literal keys, `=>`, cuts (`^ =>`, and the cut of `:` keys),
  unwrapping (`~`), and references to group rules.
* Generics: `set<a> = #6.258([* a]) / [* a]` and `set<transaction_input>`.
  Generic rules stay generic in the AST (`Ty.param`), and arguments are
  substituted when a reference is unfolded. Parameters can bound ranges, and
  arguments can be groups (the rule is then instantiated by the resolver).
* Maps must have distinct keys everywhere, as RFC 8949 §5.6 requires: data
  with a key twice in any map, even one that `any` matches or that a `.cbor`
  byte string holds, is invalid (ADR 0011).
* Lexical rules: the ABNF of RFC 8610 Appendix B as RFC 9682 updates it,
  strictly: no tabs, no bare CRs, and a final comment needs its newline
  (ADR 0008).
* Names are checked when the file compiles: an unknown name, a group used as a
  type, a duplicate rule and the wrong number of generic arguments are errors
  at that name.

Also:

* sockets and other rules extended with `/=` and `//=`;
* names with `-`, `.`, `$` and `@`;
* optional commas between entries, and `;` comments;
* the rest of the prelude (`tdate`, `biguint`, `bigint`, `encoded-cbor`,
  `float16` … `float64`, `number`, `time`, ...);
* representation types: `#0` to `#7`, `#mt.ai` (`#0.24` is 0 to 255, `#2.1` a
  byte string of one byte), `#6(t)`, `#6.<num>(t)` (RFC 9682), `#7.n` for any
  simple value, and `#`; unassigned simple values are data too;

## CDDL blocks in Lean

The body of a `cddl N where` block is CDDL, exactly as in a `.cddl` file,
read by the same parser and resolver:

```lean
cddl Net where
  ; A comment before a rule becomes the docstring of its constant.
  $address /= [4, bytes .size 4]
  $address /= [6, bytes .size 16]
  packet = { src: $address  dst: $address  ? time-to-live: 0 .. 255 }
```

The body runs up to the first line that starts in column 0, so rules must be
indented. Comments inside a block are CDDL comments (`;`), not Lean ones
(`--`). Errors point at the offending token in the Lean file.

## Reading `.cddl` files

In Lean:

```lean
cddl_file conway "conway.cddl"          -- relative to this Lean file
cddl_file conway "crypto.cddl" "conway.cddl"   -- several files, read as one
```

defines a constant per rule (`conway.transaction_body`, `conway.«$hash32»`)
and a schema `conway` rooted at the first rule, just as a `cddl` block does.
`cddl_schema` and later `cddl` blocks can use these rules. Errors in the
file are compile errors. Rules that use what the core can't express yet are
left out with a warning, along with the rules that depend on them, so the
rest of a large schema stays usable.

Lake can't see from a Lean file that it reads `.cddl` files, so tell it in
the lakefile: an `input_dir` (or `input_file`) target for the files, listed in
the library's `needs`. Changing one of them then rebuilds the library's
modules. This repository does that for its tests:

```toml
[[input_dir]]
name = "testCddl"
path = "CwtchTest/cddl"
text = true
filter = {extension = ["cddl"]}

[[lean_lib]]
name = "CwtchTest"
needs = ["testCddl"]
```


## The `cwtch` command

```
lake build cwtch          # builds .lake/build/bin/cwtch
cwtch check    SCHEMA...   # report every problem in a schema
cwtch format   SCHEMA...   # print a schema in a standard layout
cwtch rules    SCHEMA...   # list rules, their kinds, and whether each is usable
cwtch validate [--rule NAME] [--hex] [--annotate] [--format text|json]
                [--encoding PROFILE [--all-violations]] (--cbor DATA)...
                [--cbor-list FILE] [--max-input BYTES] SCHEMA...
cwtch generate [--rule NAME] [--count N] [--seed N] [--depth N] [--refused]
                [--invalid [--coverage]] [--format text|json] [--out DIR] SCHEMA...
```

`example/` has small specs and CBOR files, valid and not, to try these on;
see `example/README.md`.

`validate` checks binary CBOR (or hex, with `--hex`; `-` reads standard
input) against a rule, by default the first. It needs only the rules that
rule uses, so it works even if other parts of the schema aren't supported.
Exit status is 0 for success, 1 for errors in a schema or invalid data, and 2
for input that couldn't be read. `cwtch --help` has the details.

`validate` can check many inputs against the same schema, which is read
once: repeat `--cbor`, or name the inputs in a file, one per line, with
`--cbor-list` (`-` reads the list from standard input). An input that can't
be read is reported and the others are still checked.

An input larger than `--max-input` bytes (64 MiB by default) isn't checked,
and has no verdict (exit status 2). Checking takes memory: about 100 bytes
for each byte of input when the data is many small items (several times
that to explain why a long array doesn't match), about 25 for long strings. Running out of memory can't be caught, and ends `cwtch` with
exit status 1, the status for invalid data, so keep the limit within the
memory available.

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
refused: [255, 104]  (refused at $: the array ends after 2 items, but expected 1 more uint)
```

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

`--encoding PROFILE` writes each value in a profile, as for `validate`:
`deterministic` sorts map keys bytewise, `preferred` narrows floats to the
narrowest width that holds them (`Cwtch/CBOR/Write.lean`). A value is kept only
if, as written, it keeps the profile's rules and still gets its verdict.
That check matters, because map types pick members in the map's order
(ADR 0004): with `m = { 1*1 tstr => any, "x" => uint }`, `{"y": 2, "x": 1}`
matches but `{"x": 1, "y": 2}` doesn't, so sorting its keys loses the value.
In Conway, sorting never changed a verdict.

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
{"nam": "", "age": 100}  (key at $; fails at $: missing name: tstr)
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

`format` keeps comments before and after each rule and each group entry, and
moves comments from anywhere else (inside a type choice, say) to the nearest
of those places.

## Modularity

Each rule is a Lean constant, so CDDL is shared with Lean's own modules:

```lean
-- Crypto.lean
cddl Crypto where
  hash32 = bytes .size 32

-- Ledger.lean
import Crypto

open Crypto in
cddl Ledger where
  transaction_input = [transaction_id : hash32, index : uint]

cddl_schema inputSchema := Ledger.transaction_input
```

`cddl Ledger where ...` defines `Ledger.transaction_input` and a schema
`Ledger` with the block's rules plus everything they use. `cddl_schema`
collects a schema rooted at any rule, following references across modules,
much like Huddle's `collectFrom`. If two different rules with the same CDDL
name end up in one schema, that's an error.

## How matching works

Matching follows RFC 8610, which defines it as a parsing expression grammar
(Appendix A; see ADR 0004):

* repetitions are greedy, so `[* uint, uint]` matches nothing, and
  `[? uint, uint]` doesn't match `[1]`;
* choices are ordered: `a // b` tries `b` only if `a` fails;
* in a map, each pick takes the first member (in the map's order) whose key
  and value match (§3.5.3), so a wildcard listed before a specific key takes
  it first. List specific entries before wildcards, as the RFC recommends;
* a cut (`^ =>`, or a `:` key) locks in the first member whose key matches:
  `{? "a": uint, * tstr => any}` rejects `{"a": "x"}` (§3.5.4).

There is no search over counts or choices. But an ordered choice whose
alternatives begin with the same recursive part, such as `t = [t, 0] / [t, 1] /
int`, checks that part once per alternative, so the work can double with each
level of nesting in the data. To prevent this, the validator remembers,
within one validation, the outcome of each check of a type that reaches a
recursive rule against a data item, and reuses it rather than checking again
(ADR 0012). Items are numbered once decoded; the CBOR a byte string holds under
`.cbor` is numbered as it is decoded, apart from the rest. Schemas without
recursion don't remember anything. The validator that remembers is proved to
give the same outcomes as the one that doesn't, so the validator decides the
semantics: data is valid if and only if `validate` accepts it with enough fuel
(`valid_iff_validate`).

## Not yet

* `~` and `&` on rules from other `cddl` blocks or modules, and group
  arguments to them.
* Proofs by `decide +kernel` over schemas that reach `.cbor`: the kernel
  can't unfold the decoder, which uses well-founded recursion. Validation
  at run time, and `validate_sound`, are unaffected.
* Renaming on import: a schema can't hold two rules with the same CDDL name.

## Possible next steps

* Validating real Conway transactions: every rule of cuddle's conway.cddl
  can now be used.
* Differential testing against cuddle's validator on generated data.
* Schema inclusion ("is every Babbage value still valid under Conway?") for
  the fragment without control operators.

## Building

```
nix develop   # or `direnv allow`: elan, lean-tui and lean-prism
lake build
lake test
lake build cwtch
```

To build just the `cwtch` tool with Nix, without the dev shell:

```
nix build              # result/bin/cwtch
nix run . -- check example/sensor.cddl
```

This uses nixpkgs' Lean, which must match `lean-toolchain`; the build stops
with an error if they differ.

The Lean version is pinned in `lean-toolchain` (v4.35.0, the version
lean-prism supports).
