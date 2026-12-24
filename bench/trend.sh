#!/usr/bin/env bash
# Benchmarks to watch over time: the everyday workload on the Conway schema,
# and the larger inputs of bench/README.md, measured with hyperfine (2.0 or
# later). Nothing here fails on a slow result; bench/guards.sh is for that.
#
#   bench/trend.sh [DIR]       # after `lake build cwtch bench-gen`
#
# DIR (default bench-results) gets hyperfine.json, hyperfine's own record;
# summary.md, a table of the results; and, in the format of
# github-action-benchmark's customSmallerIsBetter, one file per measure:
#
#   time.json          median wall-clock time, in seconds
#   instructions.json  median count of CPU instructions, in millions, when
#                      the machine lets hyperfine count them: much steadier
#                      than time on a shared machine
#   memory.json        median peak resident memory, in MB
#
# Needs hyperfine, jq and curl (the Conway schema is downloaded at a pinned
# revision). CWTCH, BENCH_GEN and BENCH_WORK are as for bench/guards.sh;
# TREND_RUNS sets the runs per benchmark (default 10).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
CWTCH=${CWTCH:-$root/.lake/build/bin/cwtch}
BENCH_GEN=${BENCH_GEN:-$root/.lake/build/bin/bench-gen}
work=${BENCH_WORK:-$(mktemp -d)}
out=$(realpath -m "${1:-bench-results}")
runs=${TREND_RUNS:-10}
s=$root/bench/schemas
mkdir -p "$work" "$out"

for tool in hyperfine jq curl; do
  command -v $tool >/dev/null || { echo "bench/trend.sh needs $tool" >&2; exit 2; }
done
[ -x "$CWTCH" ] && [ -x "$BENCH_GEN" ] || {
  echo "build them first: lake build cwtch bench-gen" >&2; exit 2; }

# The Conway schema, from cuddle (Apache-2.0), at a fixed revision.
cuddle=ca2e6286ff20ee809741e2eddd6feef7c344d63f
conway=$work/conway.cddl
if ! echo "ca3a233c74e13321588f0fabc6b430c011f13fdd978f79090902123e34946ff7  $conway" | sha256sum -c --status 2>/dev/null; then
  curl -fsSL -o "$conway" \
    "https://raw.githubusercontent.com/IntersectMBO/cuddle/$cuddle/example/cddl-files/conway.cddl"
  echo "ca3a233c74e13321588f0fabc6b430c011f13fdd978f79090902123e34946ff7  $conway" | sha256sum -c --quiet
fi

# 2000 generated transactions, named in a list with their full paths, and
# the first 200 of them.
if [ ! -s "$work/tx.list" ]; then
  rm -rf "$work/tx"
  "$CWTCH" generate --rule transaction --count 2000 --seed 1 --out "$work/tx" "$conway" >/dev/null
  find "$work/tx" -name '*.cbor' | sort > "$work/tx.list"
fi
head -200 "$work/tx.list" > "$work/tx200.list"

gen() { local f=$work/$1-$2; [ -e "$f" ] || "$BENCH_GEN" "$1" "$2" "$f" >/dev/null; echo "$f"; }

c=$CWTCH
# Each benchmark: a name, then its command. The history is kept by name, so
# rename one only on purpose. Each takes at most about a second.
benchmarks=(
  "conway: validate 2000 transactions"
    "$c validate --rule transaction --cbor-list $work/tx.list $conway"
  "conway: validate 200 transactions, --encoding preferred"
    "$c validate --rule transaction --encoding preferred --cbor-list $work/tx200.list $conway"
  "conway: check"                      "$c check $conway"
  "conway: format"                     "$c format $conway"
  "conway: generate 200 transactions"  "$c generate --rule transaction --count 200 --seed 1 $conway"
  "conway: generate 100 near misses"   "$c generate --rule transaction --invalid --count 100 --seed 1 $conway"
  "conway: generate 50 block variants" "$c generate --rule block --variants --count 50 --seed 1 $conway"
  "decode 10M items, any"              "$c validate --cbor $(gen arr 10000000) $s/any.cddl"
  "map of 1M keys, any"                "$c validate --cbor $(gen map 1000000) $s/any.cddl"
  "regex over 300k strings"            "$c validate --cbor $(gen strs 300000) $s/regex-array.cddl"
  "recursive schema, 3M items (ADR 0012)" "$c validate --cbor $(gen arr 3000000) $s/recursive-array.cddl"
  "embedded alternatives, 18 deep (known limit)" "$c validate --cbor $(gen pegembedalts 18) $s/peg-embedded-alts.cddl"
  "parse a 30k-entry line"             "$c check $(gen long 30000)"
)

args=()
for ((i = 0; i < ${#benchmarks[@]}; i += 2)); do
  args+=(--command-name "${benchmarks[i]}" "${benchmarks[i + 1]}")
done

# A run that exits with a status other than 0 stops hyperfine, so a
# benchmark that breaks shows up here rather than as a fast time.
hyperfine --warmup 1 --runs "$runs" -N \
  --export-json "$out/hyperfine.json" \
  --export-markdown "$out/summary.md" \
  "${args[@]}"

jq -e '.schema_version >= 2' "$out/hyperfine.json" >/dev/null || {
  echo "bench/trend.sh reads the JSON of hyperfine 2.0 or later" >&2; exit 2; }

# measure KEY UNIT SCALE DIGITS: each benchmark's median of KEY, divided by
# SCALE, for the benchmarks that have it.
measure() {
  jq --arg key "$1" --arg unit "$2" --argjson scale "$3" --argjson digits "$4" '
    def r: (. / $scale * pow(10; $digits) | round) / pow(10; $digits);
    [.results[] | .summary[$key] as $m | select($m != null and $m.count > 0) | {
      name: .name,
      unit: $unit,
      value: ($m.median | r),
      range: "± \($m.stddev | r)",
      extra: "min \($m.min | r), max \($m.max | r), \($m.count) runs"
    }]' "$out/hyperfine.json"
}
measure time_wall_clock s 1 4 > "$out/time.json"
measure memory_peak_resident MB 1e6 1 > "$out/memory.json"
measure instructions "M instructions" 1e6 1 > "$out/instructions.json"
if [ "$(jq length "$out/instructions.json")" -eq 0 ]; then
  rm "$out/instructions.json"
  echo "(no instruction counts: this machine doesn't let hyperfine read them)"
fi

if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
  { echo "### Benchmarks"; echo; cat "$out/summary.md"; } >> "$GITHUB_STEP_SUMMARY"
fi
echo "wrote $out"
