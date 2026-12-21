# Examples for the `cwytch` command

Small CDDL specs, and CBOR data for each: some valid, some not. Build the
command from the repository's root with `lake build cwytch`, then, from this
directory:

```
CWYTCH=../.lake/build/bin/cwytch
$CWYTCH validate --cbor person-valid.cbor person.cddl
```

(or `lake exe cwytch …` from the root, with `example/` in front of each path).

## The specs

| Spec | Shows |
| --- | --- |
| `person.cddl` | A map with named fields, a range, an optional repeated entry, a wildcard, and cuts |
| `sensor.cddl` | An array with sizes, a tagged date (`tdate`), a repetition of nested arrays, a text choice, and a rule that isn't supported yet |
| `envelope.cddl` | CBOR inside a byte string (`#6.24(bytes .cbor …)`), integer keys, and a generic rule (`set<a>`) |
| `format-me.cddl` | A messy file for `cwytch format` |

## The data

| File | Against | Verdict |
| --- | --- | --- |
| `person-valid.cbor` | `person.cddl` | valid |
| `person-valid.hex` | `person.cddl`, with `--hex` | valid |
| `person-indefinite.hex` | `person.cddl`, with `--hex` | valid, but the map has an indefinite length: not with `--encoding preferred` |
| `person-bad-age.cbor` | `person.cddl` | `age` is 200, outside `0 .. 150` |
| `person-no-name.cbor` | `person.cddl` | `name` is missing |
| `person-bad-phone.cbor` | `person.cddl` | a phone's kind is `"fax"` |
| `sensor-valid.cbor` | `sensor.cddl` | valid |
| `sensor-too-hot.cbor` | `sensor.cddl` | a reading of 130 °C, above 125 |
| `sensor-short-id.cbor` | `sensor.cddl` | the sensor id is 7 bytes, not 8 |
| `sensor-untagged-date.cbor` | `sensor.cddl` | the date isn't tagged 0 |
| `envelope-valid.cbor` | `envelope.cddl` | valid |
| `envelope-tagged-set.cbor` | `envelope.cddl` | valid: the signatures are tagged 258 |
| `envelope-bad-message.cbor` | `envelope.cddl` | the message inside the bytes has a text sequence number |
| `envelope-short-signature.cbor` | `envelope.cddl` | a signature is 63 bytes, not 64 |
| `envelope-not-cbor.cbor` | `envelope.cddl` | the payload bytes aren't CBOR |
| `envelope-unsorted.cbor` | `envelope.cddl` | valid, but the message's keys aren't sorted: not with `--encoding deterministic` |

`CwytchTest/Examples.lean` checks these verdicts. Lake reruns it only when that
file changes, so after changing only files here, run
`lake env lean CwytchTest/Examples.lean` from the repository's root.

## Things to try

When data doesn't match, `validate` says where and why, and shows the data
pruned to the parts that failed (`✓` matched, `✗` failed, `·` not checked):

```
$ $CWYTCH validate --cbor sensor-too-hot.cbor sensor.cddl
invalid: sensor-too-hot.cbor does not match report
  at $[2][1][0]: expected -40..125

✗ $ […] (3 items) : report = [sensor-id: bstr .size 8, taken-at: #6.0(tstr), readings: [*…  ← item 2 should be readings: [* reading]
  ✓ … 2 more, matching
  ✗ [2] […] (2 items) : [* reading]  ← 1 item left over, from item 1
    ✓ … 1 more, matching
    ✗ [1] […] (2 items) : reading = [celsius: -40..125, quality: quality]  ← left over: a repetition of reading stopped here, as this doesn't match it
      ✗ [0] 130 : -40..125  ← expected -40..125
      · … 1 not checked
```

Matching goes inside byte strings that hold CBOR:

```
$ $CWYTCH validate --cbor envelope-bad-message.cbor envelope.cddl
invalid: envelope-bad-message.cbor does not match envelope
  at $[0]#6.24<cbor>[1]: expected uint
…
```

`--annotate` shows all of the data, matching or not:

```
$ $CWYTCH validate --annotate --cbor person-valid.cbor person.cddl
valid: person-valid.cbor matches person
✓ $ {…} (4 entries) : person = {name: tstr, age: 0..150, ? email: tstr, ? phones: [+ phone]…
  ✓ ["name"] "Ada" (3 bytes) : "name" => tstr
  ✓ ["age"] 36 : "age" => 0..150
  ✓ ["phones"] […] (1 item) : "phones" => [+ phone]
    ✓ [0] […] (2 items) : phone = [kind: "home" / "work" / "mobile", number: tstr]
      ✓ [0] "work" (4 bytes) : "work"
      ✓ [1] "555-0100" (8 bytes) : tstr
  ✓ ["nickname"] "Countess" (8 bytes) : tstr => any
```

`check` reports what isn't supported yet; `validate` still works when the rule
it checks against doesn't use it:

```
$ $CWYTCH check sensor.cddl
sensor.cddl:16:29: not supported yet: .regexp with \p{…} (Unicode categories)
4 rules: 0 error(s), 1 not supported yet
$ $CWYTCH rules sensor.cddl
report        type   ok
reading       type   ok
quality       type   ok
station-name  type   not supported yet: .regexp with \p{…} (Unicode categories)
```

`format` prints a spec in a standard layout:

```
$ $CWYTCH format format-me.cddl
```

## Regenerating the data

The CBOR files are written by `generate.lean`, with cwytch's own encoder.
From the repository's root:

```
lake env lean --run example/generate.lean
```
