#!/bin/bash
# runs-on pools (R-250 phase 0, shadow only): pnp-gcp may be named per run by the intake's pool input, and by NOTHING else.
set -u
cd "$(dirname "$0")/.." || exit 2
pass=0; failed=0; ok() { pass=$((pass+1)); echo "ok   $1"; }; bad() { failed=$((failed+1)); echo "FAIL $1"; }
A=.github/workflows/authoritative.yml; L=.github/workflows/library-build.yml
line=$(grep -n '^    runs-on: \${{ contains(fromJSON' "$A" | head -1 | cut -d: -f2-)
[ "$(grep -c '^    runs-on: \${{ contains(fromJSON' "$A")" = 1 ] && ok "one pooled runs-on line in the check job" || bad "the pooled runs-on line is missing or repeated"
first=$(printf '%s' "$line" | grep -oE "fromJSON\('\[[^]]*\]'\), inputs\.pool\)" | sed -E "s/^fromJSON\('(.*)'\), inputs\.pool\)$/\1/")
second=$(printf '%s' "$line" | grep -oE "fromJSON\('\[[^]]*\]'\), vars\.CHECK_RUNNER\)" | sed -E "s/^fromJSON\('(.*)'\), vars\.CHECK_RUNNER\)$/\1/")
[ "$first" = '["pnp-4core","pnp-8core","pnp-2core","pnp-gcp"]' ] && ok "the per-run list (tested against inputs.pool) names pnp-gcp: $first" || bad "the per-run list is $first"
[ "$second" = '["pnp-4core","pnp-8core","pnp-2core"]' ] && ok "the CHECK_RUNNER list (a repository variable, every run) does NOT name pnp-gcp: $second" || bad "the CHECK_RUNNER list is $second"
grep -q 'pnp-gcp' "$L" && bad "library-build.yml names pnp-gcp" || ok "library-build.yml does not name pnp-gcp"
[ "$(grep -c 'pnp-gcp' "$A")" -ge 1 ] && ! grep -nE 'pnp-gcp' "$A" | grep -v -E '^(6[0-9]|7[0-9]):' | grep -q . && ok "pnp-gcp appears only in the check job's runs-on block" || bad "pnp-gcp appears elsewhere in authoritative.yml: $(grep -n pnp-gcp "$A" | cut -d: -f1 | tr '\n' ' ')"
grep -q '^    runs-on: ubuntu-24.04$' "$A" && ok "the read job stays on the hosted ubuntu-24.04" || bad "the read job's runner changed"
echo "runs-on-pool: $pass passed, $failed failed"; [ $failed -eq 0 ]
