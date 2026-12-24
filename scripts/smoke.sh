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

exit $failed
