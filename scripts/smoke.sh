#!/usr/bin/env bash
# A smoke test of the cwtch binary on the files in example/: each command runs
# and gives the exit status it should. The library's tests check the output
# itself (CwtchTest/Examples.lean, CwtchTest/Cli.lean).
#
#   scripts/smoke.sh           # after `lake build cwtch`
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
CWTCH=${CWTCH:-$root/.lake/build/bin/cwtch}
cd "$root/example" || exit 2
failed=0

# expect STATUS ARGS...: cwtch ARGS exits with STATUS.
expect() {
  local want=$1; shift
  "$CWTCH" "$@" >/dev/null 2>&1
  local got=$?
  if [ $got -eq "$want" ]; then echo "ok    cwtch $*"
  else echo "FAIL  cwtch $*: exit status $got, expected $want"; failed=1; fi
}

expect 0 --version
expect 0 --help
expect 0 check person.cddl envelope.cddl sensor.cddl
expect 0 rules sensor.cddl
expect 0 format format-me.cddl
expect 0 validate --cbor person-valid.cbor person.cddl
expect 0 validate --hex --cbor person-valid.hex person.cddl
expect 1 validate --cbor person-bad-age.cbor person.cddl
expect 1 validate --format json --annotate --cbor sensor-too-hot.cbor sensor.cddl
expect 1 validate --encoding deterministic --cbor envelope-unsorted.cbor envelope.cddl
expect 2 validate --cbor no-such-file.cbor person.cddl
expect 2 validate --max-input 10 --cbor person-valid.cbor person.cddl
expect 0 generate --count 5 person.cddl
expect 0 generate --invalid --count 5 person.cddl
expect 0 generate --variants --encoding deterministic --count 5 person.cddl
expect 2 check /dev/null/missing.cddl
expect 1 check ../CwtchTest/cddl/broken.cddl

# --rule picks a rule other than the first; --all-violations lists every rule
# of the profile the data breaks.
expect 0 validate --rule phone --hex --cbor - person.cddl <<< '8264686f6d656131'
expect 1 validate --rule phone --cbor person-valid.cbor person.cddl
expect 1 validate --encoding deterministic --all-violations --cbor envelope-unsorted.cbor envelope.cddl

# --cbor-list reads the inputs from a file; the status is the worst of theirs.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
printf 'person-valid.cbor\n' > "$work/valid.list"
printf 'person-valid.cbor\nperson-bad-age.cbor\n' > "$work/mixed.list"
expect 0 validate --cbor-list "$work/valid.list" --cbor person-valid.cbor person.cddl
expect 1 validate --cbor-list "$work/mixed.list" person.cddl

# --out writes one file per value, and each is valid.
expect 0 generate --count 3 --seed 1 --out "$work/out" person.cddl
written=$(ls "$work/out" 2>/dev/null | wc -l)
if [ "$written" -eq 3 ]; then echo "ok    generate --out wrote 3 files"
else echo "FAIL  generate --out wrote $written files, expected 3"; failed=1; fi
for f in "$work"/out/*; do expect 0 validate --cbor "$f" person.cddl; done

# --variants of data given: bases that aren't valid, or aren't written in the
# profile, are skipped; one that can't be read leaves no verdict.
expect 0 generate --variants --count 3 --cbor person-valid.cbor --cbor person-bad-age.cbor person.cddl
expect 0 generate --variants --encoding deterministic --count 3 --cbor envelope-valid.cbor envelope.cddl
expect 1 generate --variants --encoding deterministic --count 3 --cbor envelope-unsorted.cbor envelope.cddl
expect 2 generate --variants --count 3 --cbor no-such-file.cbor --cbor person-valid.cbor person.cddl
expect 2 generate --cbor person-valid.cbor person.cddl

# Output cut short by the reader (`| head`) ends quietly, with the status a
# SIGPIPE would give.
status=$("$CWTCH" generate --count 20000 person.cddl 2>/dev/null | head -n 1 >/dev/null; echo "${PIPESTATUS[0]}")
stderr=$( { "$CWTCH" generate --count 20000 person.cddl | head -n 1 >/dev/null; } 2>&1 )
if [ "$status" -eq 141 ] && [ -z "$stderr" ]; then echo "ok    cwtch generate … | head"
else echo "FAIL  cwtch generate … | head: exit status $status, stderr: $stderr"; failed=1; fi

exit $failed
