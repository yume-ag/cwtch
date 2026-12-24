# The CDDL covered, and how matching works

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
  simple value, and `#`; unassigned simple values are data too.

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
