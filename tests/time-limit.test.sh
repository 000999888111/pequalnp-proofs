#!/bin/bash
# The checker's time limit (RERUN-LIMIT, 1 Dec): 1200 s + 240 per listed outside module, at most 2700; reductions 600;
# the time-limit re-run (cores=all, which only the intake's time-limit re-run and its pool shadow send; RERUN-LIMIT-2) gets
# 1.5 times, still at most 2700.
set -u
cd "$(dirname "$0")/.." || exit 2
pass=0; failed=0; ok() { pass=$((pass+1)); echo "ok   $1"; }; bad() { failed=$((failed+1)); echo "FAIL $1"; }
A=.github/workflows/authoritative.yml
grep -q '^      POOL: \${{ inputs.pool }}$' "$A" && ok "the job's env carries POOL from inputs.pool" || bad "no POOL in the job's env"
block=$(sed -n '/^          limit=\$(( 1200 + 240/,/^          echo "time limit for the checker: \$limit s"$/p' "$A" | sed 's/^          //')
[ -n "$block" ] || { bad "the limit block is not found"; echo "time-limit: $pass passed, $failed failed"; exit 1; }
W=$(mktemp -d "${TMPDIR:-.}/tl.XXXXXX"); mkdir -p "$W/in"; trap 'rm -rf "$W"' EXIT
lim() { # n imports, kind, pool, cores
  : > "$W/in/outside-imports.txt"; i=0; while [ "$i" -lt "$1" ]; do echo M >> "$W/in/outside-imports.txt"; i=$((i+1)); done
  printf '%s' "$2" > "$W/in/gap.kind"
  W="$W" POOL="$3" CORES="$4" bash -c "$block" | sed -n 's/^time limit for the checker: \([0-9]*\) s$/\1/p'; }
check() { got=$(lim "$1" "$2" "$3" "$4"); [ "$got" = "$5" ] && ok "imports $1, kind '${2}', pool '${3}', cores '${4}': $got s" || bad "imports $1, kind '${2}', pool '${3}', cores '${4}': $got s, wanted $5"; }
check 0 check '' '' 1200
check 2 check standard '' 1680
check 6 check pnp-4core '' 2640
check 7 check '' '' 2700
check 0 check pnp-8core all 1800
check 2 check pnp-8core all 2520
check 3 check pnp-8core all 2700
check 0 check pnp-8core '' 1200
check 0 check pnp-gcp all 1800
check 2 check pnp-gcp all 2520
check 0 check standard all 1800
check 0 check pnp-gcp '' 1200
check 2 reduce pnp-8core all 600
echo "time-limit: $pass passed, $failed failed"; [ $failed -eq 0 ]
