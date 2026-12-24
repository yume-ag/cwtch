#!/usr/bin/env bash
# Complexity guards: checks that fail when a case grows faster than it should.
#
# A ratio guard runs a case at size n and 4n and fails if the time grows by
# more than its limit: about 4 is linear, 16 quadratic. A ratio doesn't depend
# on how fast the machine is, so it holds on a noisy CI runner. A time guard
# runs a case once, at a size where the exponential behaviour it guards
# against would never finish, and fails if it isn't done within its limit.
# Every run also has to end with the exit status the case expects. (A schema
# cwtch reports as "not supported yet" still exits 0.)
#
#   bench/guards.sh            # after `lake build cwtch bench-gen`
#   CWTCH=path/to/cwtch BENCH_GEN=path/to/bench-gen bench/guards.sh
#
# Inputs go in $BENCH_WORK (a fresh temporary directory by default).
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
CWTCH=${CWTCH:-$root/.lake/build/bin/cwtch}
BENCH_GEN=${BENCH_GEN:-$root/.lake/build/bin/bench-gen}
work=${BENCH_WORK:-$(mktemp -d)}
mkdir -p "$work"
schemas=$root/bench/schemas
# The longest any one run may take, ratio guards included: a hang fails.
max_seconds=${GUARD_TIMEOUT:-30}
# Runs at each size of a ratio guard; the fastest counts.
runs=${GUARD_RUNS:-3}

failed=0
report=()

# gen KIND N: the path of bench-gen's KIND input of size N, written once.
gen() {
  local out=$work/$1-$2
  [ -e "$out" ] || "$BENCH_GEN" "$1" "$2" "$out" >/dev/null || { echo "bench-gen $1 $2 failed"; return 1; }
  echo "$out"
}

# timed SECONDS EXPECT ARGS...: run cwtch once; print its time in seconds,
# or fail with what went wrong.
timed() {
  local limit=$1 expect=$2; shift 2
  local start=$EPOCHREALTIME
  timeout "$limit" "$CWTCH" "$@" >/dev/null 2>&1
  local rc=$? end=$EPOCHREALTIME
  if [ $rc -eq 124 ]; then echo "timed out after ${limit} s"; return 1; fi
  if [ $rc -ne "$expect" ]; then echo "exit status $rc, expected $expect"; return 1; fi
  awk -v a="$start" -v b="$end" 'BEGIN { printf "%.3f", b - a }'
}

# fastest EXPECT ARGS...: the fastest of $runs runs.
fastest() {
  local best="" t i
  for ((i = 0; i < runs; i++)); do
    t=$(timed "$max_seconds" "$@") || { echo "$t"; return 1; }
    best=$(awk -v a="$best" -v b="$t" 'BEGIN { print (a == "" || b < a) ? b : a }')
  done
  echo "$best"
}

pass() { report+=("ok    $1"); echo "ok    $1"; }
fail() { report+=("FAIL  $1"); echo "FAIL  $1"; failed=1; }

# expand SCALE ARGS...: ARGS into the array `args`, with each `@KIND:N`
# replaced by bench-gen's KIND input of size N × SCALE. On failure, says why
# in `err`.
expand() {
  local scale=$1 a; shift
  args=()
  for a in "$@"; do
    if [[ $a =~ ^@([a-z-]+):([0-9]+)$ ]]; then
      a=$(gen "${BASH_REMATCH[1]}" $((BASH_REMATCH[2] * scale))) || { err=$a; return 1; }
    fi
    args+=("$a")
  done
}

# ratio NAME LIMIT EXPECT ARGS...: run with every input at its size, then at
# four times its size, and compare the times. Four, not two, so that the fixed
# cost of a run blurs the difference between linear and quadratic less.
ratio() {
  local name=$1 limit=$2 expect=$3; shift 3
  local a b r
  expand 1 "$@" || { fail "$name: $err"; return; }
  a=$(fastest "$expect" "${args[@]}") || { fail "$name: at size ×1, $a"; return; }
  expand 4 "$@" || { fail "$name: $err"; return; }
  b=$(fastest "$expect" "${args[@]}") || { fail "$name: at size ×4, $b"; return; }
  r=$(awk -v a="$a" -v b="$b" 'BEGIN { printf "%.2f", b / (a > 0.001 ? a : 0.001) }')
  local line="$name: ${a} s, then ${b} s at four times the size: ×$r (limit ×$limit)"
  if awk -v r="$r" -v l="$limit" 'BEGIN { exit !(r <= l) }'; then pass "$line"; else fail "$line"; fi
}

# within NAME SECONDS EXPECT ARGS...: run once, done within SECONDS.
within() {
  local name=$1 limit=$2 expect=$3; shift 3
  local t
  expand 1 "$@" || { fail "$name: $err"; return; }
  t=$(timed "$limit" "$expect" "${args[@]}") || { fail "$name: $t"; return; }
  pass "$name: ${t} s (limit $limit s)"
}

[ -x "$CWTCH" ] && [ -x "$BENCH_GEN" ] || {
  echo "build them first: lake build cwtch bench-gen" >&2; exit 2; }
echo "inputs in $work"
s=$schemas

# Ratio guards. Linear cases have limit 6. Sizes are chosen so that the
# larger run takes 0.2 to 0.5 s on a laptop.
ratio "decode, long array, any"        6   0 validate --cbor @arr:400000 "$s/any.cddl"
ratio "repetition, [* int]"            6   0 validate --cbor @arr:400000 "$s/int-array.cddl"
ratio "group repetition in an array"   6   0 validate --cbor @arr:150000 "$s/group-array.cddl"
ratio "group repetition in a map"      6   0 validate --cbor @map:60000 "$s/group-map.cddl"
ratio "distinct keys, large map"       6   0 validate --cbor @map:60000 "$s/any.cddl"
ratio "distinct keys, deterministic"   6   0 validate --encoding deterministic --cbor @map:30000 "$s/any.cddl"
ratio "distinct keys, map keys"        6   1 validate --cbor @mapkeys:30000 "$s/any.cddl"
ratio "byte strings"                   6   0 validate --cbor @bstr:4000000 "$s/any.cddl"
ratio "regex over many strings"        6   0 validate --cbor @strs:50000 "$s/regex-array.cddl"
# Data and rules both grow: a lookup linear in the rules makes this ×16.
ratio "rule lookup"                    6   0 validate --cbor @arr:60000 @lookup:1500
ratio "parse, one long line"           6   0 check @long:10000
ratio "parse, nested parentheses"      6   0 check @parens:20000
ratio "format, nested parentheses"     6   0 format @parens:8000
ratio "resolve, alias chain"           6   0 check @chain:4000
ratio "resolve, many rules"            6   0 check @many:1000
# Known: checking the encoding of nested .cbor grows faster than n² (×25
# to ×40 here). The limit only keeps it from getting worse.
ratio "strict decoding, nested .cbor"  120 0 validate --encoding deterministic --cbor @cbornest:100 "$s/cbor-nest.cddl"

# Time guards, for exponential growth. Before ADR 0012 the PEG cases took
# over 30 s nested 40 deep; here they are nested 200 deep.
within "PEG, choice of groups (ADR 0012)"  5 0 validate --cbor @pegnest:200 "$s/peg-group.cddl"
within "PEG, choice of types (ADR 0012)"   5 0 validate --cbor @pegnest:200 "$s/peg-type.cddl"
within "PEG, inline array (ADR 0012)"      5 0 validate --cbor @peginline:200 "$s/peg-inline.cddl"
within "PEG, embedded CBOR (ADR 0012)"     5 0 validate --cbor @pegembed:200 "$s/peg-embedded.cddl"
within "generic arguments"                 5 0 check @generic-args:40
within "regex of a billion states"         5 1 validate --cbor @tstr:10 "$s/regex-huge.cddl"
within "generate, a huge .size"            5 0 generate --count 3 "$s/size-huge.cddl"
# These once overflowed the stack.
within "10M items, definite length"       20 0 validate --cbor @arr:10000000 "$s/any.cddl"
within "10M items, indefinite length"     20 0 validate --cbor @iarr:10000000 "$s/any.cddl"

echo
if [ $failed -ne 0 ]; then echo "some guards failed"; else echo "all guards passed"; fi
if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
  { echo "### Complexity guards"; echo; echo '```'; printf '%s\n' "${report[@]}"; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
fi
exit $failed
