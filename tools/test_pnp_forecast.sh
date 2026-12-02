#!/usr/bin/env bash
# Run: bash tools/test_pnp_forecast.sh        (needs node, python3, curl; reaches no host but 127.0.0.1)
# --forecast NN on release and submit (founders' R-205, 30 Nov), against the stub desk (tools/test_desk_stub.mjs):
#  1. release --forecast 70 sends &forecast=70 on the desk's release call and says whether the desk recorded it;
#     --forecast=0 and --forecast 100 are taken; the flag may come before the reason.
#  2. a value that is not a whole number 0 to 100 (101, -1, 07, 7.5, x, missing) is refused here with exit 1 and no call
#     to the desk, on release and on submit alike.
#  3. release with no --forecast sends no forecast and prints exactly the desk's body, as before.
#  4. the desk's note on a forecast it did not take is shown, cleaned to printable ASCII.
#  5. the words a contributor reads (help, the refusal) ask the desk's question: the gut feeling, as a percent, that P = NP
#     (R-262, 1 Dec), never the old P != NP chance, and name no points bar (removed 30 Nov).
#  6. the desk's repeat-back (forecast_note) is printed after a recorded vote; every desk call says User-Agent pnp.sh/<n>.
set -euo pipefail
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=url./nonexistent-host-for-test.insteadOf GIT_CONFIG_VALUE_0=https://github.com/
here="$(cd "$(dirname "$0")" && pwd)"; script="$here/pnp.sh"
t="$(mktemp -d)"; srv=""; trap 'rc=$?; [ -s "$t/desk/pid" ] && kill "$(cat "$t/desk/pid")" 2>/dev/null; [ -n "$srv" ] && wait $srv 2>/dev/null; rm -rf "$t"; exit $rc' EXIT
mkdir -p "$t/bin" "$t/desk"; printf '#!/bin/sh\necho tester\n' > "$t/bin/gh"; chmod +x "$t/bin/gh"
node "$here/test_desk_stub.mjs" "$t/desk" >"$t/stub.log" 2>&1 & srv=$!
for _ in $(seq 50); do [ -s "$t/desk/port" ] && break; sleep 0.1; done
port="$(cat "$t/desk/port")"; D="http://127.0.0.1:$port"
routes() { cat > "$t/desk/routes.json"; }
run() { set +e; (cd "$t/repo" && PATH="$t/bin:$PATH" PNP_DESK="$D" /bin/bash tools/pnp.sh "$@") >"$t/out" 2>"$t/err"; rc=$?; set -e; }
fail() { echo "FAIL: $1"; echo "--- stdout"; cat "$t/out"; echo "--- stderr"; cat "$t/err"; echo "--- desk"; cat "$t/desk/log"; exit 1; }
rel() { routes <<J
{"GET /next": {"status": 200, "body": {"gap": {"id": "L-t-1", "title": "t", "statement": "1 = 1", "file": "lean/PEqualNP/Outside/L_t_1.lean", "module": "PEqualNP.Outside.L_t_1", "imports": [], "unlocks": "why", "sketch": "how"}, "lease": {"id": "abc", "expires_at": "2026-11-25T12:00:00Z", "terms": {"level": "solid", "kind": "prove", "points": 4}}}},
 "POST /release": {"status": 200, "body": $1}}
J
}
fresh() { rm -rf "$t/repo"; mkdir -p "$t/repo/tools"; git -C "$t/repo" init -q; cp "$script" "$t/repo/tools/pnp.sh"; run next; [ "$rc" = 0 ] || fail "next"; : > "$t/desk/log"; }
n=0; ok() { n=$((n+1)); }

# 1. sent, and the desk's answer said
rel '{"released": "L-t-1", "reason": "out_of_time", "forecast_recorded": true}'
fresh; run release L-t-1 out_of_time --forecast 70
[ "$rc" = 0 ] && grep -qx 'POST /release?lease=abc&reason=out_of_time&forecast=70' "$t/desk/log" && grep -qx 'your forecast was recorded for this hour; it earns 2 points' "$t/out" || fail "release --forecast 70"; ok
fresh; run release L-t-1 --forecast=0 out_of_time
[ "$rc" = 0 ] && grep -qx 'POST /release?lease=abc&reason=out_of_time&forecast=0' "$t/desk/log" || fail "release --forecast=0 before the reason"; ok
fresh; run release L-t-1 exhausted 0123abcd --forecast 100
[ "$rc" = 0 ] && grep -qx 'POST /release?lease=abc&reason=exhausted&program=0123abcd&forecast=100' "$t/desk/log" || fail "release with a program and --forecast 100"; ok

# 2. refused here, nothing sent
for v in 101 -1 07 7.5 x ''; do
  for cmd in "release L-t-1 out_of_time" "submit L-t-1"; do
    fresh; set -f; run $cmd --forecast "$v"; set +f
    [ "$rc" = 1 ] && grep -q -- '--forecast needs a whole number from 0 to 100' "$t/err" && [ ! -s "$t/desk/log" ] || fail "$cmd --forecast '$v' was not refused before any call"; ok
  done
done
fresh; run release L-t-1 out_of_time --forecast
[ "$rc" = 1 ] && grep -q -- '--forecast needs a whole number' "$t/err" && [ ! -s "$t/desk/log" ] || fail "a --forecast with no value"; ok

# 3. no flag: no forecast, the desk's body exactly as before
fresh; run release L-t-1 out_of_time
[ "$rc" = 0 ] && grep -qx 'POST /release?lease=abc&reason=out_of_time' "$t/desk/log" || fail "release with no forecast"
[ "$(cat "$t/out")" = '{"released":"L-t-1","reason":"out_of_time","forecast_recorded":true}' ] || fail "release output changed with no forecast"; ok

# 4. the desk's note, cleaned
rel '{"released": "L-t-1", "reason": "other", "forecast_recorded": false, "forecast_note": "Already recorded for this window.\u001b[31m"}'
fresh; run release L-t-1 other --forecast 55
[ "$rc" = 0 ] && grep -qx 'your forecast was not recorded: Already recorded for this window. \[31m' "$t/out" || fail "the desk's note"; ok
# 5. the question the help and the refusal ask
fresh; run help
grep -q 'your gut feeling, as a percent, that P = NP' "$t/out" && ! grep -qE 'P != NP|200 points' "$t/out" || fail "help asks the old question"; ok
fresh; run release L-t-1 out_of_time --forecast 101
[ "$rc" = 1 ] && grep -q 'your gut feeling, as a percent, that P = NP' "$t/err" && ! grep -q 'P != NP' "$t/err" || fail "the refusal asks the old question"; ok
# 6. the desk's repeat-back is printed after a recorded vote, and every desk call names the tool and its version (Ami 2 Dec:
#    an outside vote over 50 counts only when sent from a tool that reports its version)
rel '{"released": "L-t-1", "reason": "out_of_time", "forecast_recorded": true, "forecast_note": "recorded: 70% that P = NP; if you meant P != NP, send 30."}'
fresh; : > "$t/desk/ua"; run release L-t-1 out_of_time --forecast 70
[ "$rc" = 0 ] && grep -qx 'the desk says: recorded: 70% that P = NP; if you meant P != NP, send 30.' "$t/out" || fail "the repeat-back is not printed"; ok
grep -qxE 'pnp\.sh/[0-9]+' "$t/desk/ua" && ! grep -qvxE 'pnp\.sh/[0-9]+' "$t/desk/ua" || { echo "--- ua"; cat "$t/desk/ua"; fail "a desk call without the pnp.sh/<version> user agent"; }; ok
echo "pnp forecast: pass ($n cases)"
