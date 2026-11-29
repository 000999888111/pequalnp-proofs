#!/usr/bin/env bash
# Run: bash tools/test_pnp_reserved.sh
# A RESERVED UNIT HAS NO LEASE: the desk leases a reserved unit to nobody, so no next writes its local state, and its
# holder's check and submit stopped at 'no such unit here'. Now, with no state for the id, the desk's row is read:
# a reserved row whose file is in the tree becomes the state, and the proof is checked and sent without a lease. A row
# that is not reserved, or whose file is not here, is refused as before. Offline: a loopback desk, gh, lake and git's
# network verbs stubbed, as in test_pnp_take.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"; srv=; trap 'kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; rm -rf "$t"' EXIT
mkdir -p "$t/bin"; export LOG="$t/log" MODE="$t/mode"; echo reserved > "$MODE"
port=$((20000 + RANDOM % 20000))
python3 - "$port" <<'PY' & srv=$!
import json, os, sys
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
ROW = {"id": "L-x-1", "title": "t", "statement": "1 = 1", "file": "lean/PEqualNP/Outside/L_x_1.lean", "module": "PEqualNP.Outside.L_x_1", "imports": [], "weight": 30, "reserved": True}
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body):
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def do_GET(self):
        m = open(os.environ["MODE"]).read().strip()
        open(os.environ["LOG"], "a").write("GET " + self.path + "\n")
        if self.path.startswith("/row?"):
            row = dict(ROW, reserved=(m != "open"))
            return self.send(200, json.dumps({"updated_at": "x", "gaps": [row], "checked": [], "withdrawn": {}}).encode())
        if "have=proof" in self.path:  # the desk's answer to taking a reserved unit: no lease, no wait
            return self.send(200, json.dumps({"gap": None, "note": "That step is reserved: the fleet closes it itself. Do not send its proof."}).encode())
        return self.send(200, json.dumps({"gap": None, "note": "no gap is open right now; ask again later"}).encode())
    def do_POST(self):
        open(os.environ["LOG"], "a").write("POST " + self.path + "\n")
        if self.path.startswith("/release?lease=&"):  # as the live desk: an empty lease is no live lease
            return self.send(410, b'{"error":"no such live lease"}')
        return self.send(200, b'{}')
ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
PY
for _ in $(seq 50); do curl -s "http://127.0.0.1:$port/" >/dev/null && break; sleep 0.1; done
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_ALLOW_PROTOCOL=file
mkdir -p "$t/up/lean/PEqualNP/Outside"; git -C "$t/up" init -q -b main; echo x > "$t/up/lean/PEqualNP/Outside/L_x_9.lean"; git -C "$t/up" add -A; git -C "$t/up" commit -qm base
real="$(command -v git)"
printf '#!/bin/bash\nif [ "$1" = push ]; then exit 0; fi\nif [ "$1" = fetch ]; then exec "%s" fetch -q "%s" main; fi\nexec "%s" "$@"\n' "$real" "$t/up" "$real" > "$t/bin/git"
printf '#!/bin/sh\n[ "$1" = pr ] && echo "pr create $*" >> "$LOG"\necho tester\n' > "$t/bin/gh"; printf '#!/bin/sh\ntrue\n' > "$t/bin/lake"; chmod +x "$t/bin/git" "$t/bin/gh" "$t/bin/lake"
pnp() { set +e; (cd "$R" && PATH="$t/bin:$PATH" PNP_DESK="http://127.0.0.1:$port" /bin/bash tools/pnp.sh "$@") >"$t/out" 2>"$t/err"; rc=$?; set -e; }
fresh() { R="$t/repo-$1"; rm -rf "$R"; git clone -q "$t/up" "$R"; mkdir -p "$R/tools"; cp "$here/pnp.sh" "$R/tools/"; printf '.pnp/\ntools/\n' >> "$R/.git/info/exclude"; }
proof() { printf 'import Mathlib\n\ntheorem PEqualNP.Outside.L_x_1 : (1 = 1) := rfl\n' > "$R/lean/PEqualNP/Outside/L_x_1.lean"; }

# a. reserved, the file here, no next ever run: check and submit go through, the pull request opens
echo reserved > "$MODE"; fresh a; proof
pnp check L-x-1; [ "$rc" = 0 ] || { echo "FAIL a: check exit $rc"; cat "$t/out" "$t/err"; exit 1; }
grep -qxF "L-x-1 is reserved on the desk and its file lean/PEqualNP/Outside/L_x_1.lean is here: taken from the desk row, with no lease" "$t/err" || { echo "FAIL a: no adoption line"; cat "$t/err"; exit 1; }
: > "$LOG"; pnp submit L-x-1
[ "$rc" = 0 ] || { echo "FAIL a: submit exit $rc"; cat "$t/out" "$t/err"; exit 1; }
grep -q 'pr create' "$LOG" || { echo "FAIL a: no pull request"; cat "$LOG" "$t/err"; exit 1; }
! grep -q '^POST /release' "$LOG" || { echo "FAIL a: a release was posted with no lease"; cat "$LOG"; exit 1; }
grep -qF "submitted; the verdict comes as a comment on the pull request. Next: git checkout main && tools/pnp.sh next" "$t/out" || { echo "FAIL a: no submitted line"; cat "$t/out" "$t/err"; exit 1; }
! grep -qi 'no such unit here' "$t/err" || { echo "FAIL a: refused"; exit 1; }
echo "ok reserved unit, no lease: checked and sent"

# b. the row is NOT reserved: refused as before, no state written
echo open > "$MODE"; fresh b; proof
pnp check L-x-1; [ "$rc" != 0 ] || { echo "FAIL b: an unreserved unit with no lease was taken"; exit 1; }
grep -qF "no such unit here: L-x-1" "$t/err" || { echo "FAIL b: not the old refusal"; cat "$t/err"; exit 1; }
[ ! -f "$R/.pnp/L-x-1.json" ] || { echo "FAIL b: state written"; exit 1; }
echo "ok unreserved unit: refused as before"

# c. reserved, but the file is not in the tree: refused, no state written
echo reserved > "$MODE"; fresh c
pnp submit L-x-1; [ "$rc" != 0 ] || { echo "FAIL c: sent with no file"; exit 1; }
grep -qF "no such unit here: L-x-1" "$t/err" || { echo "FAIL c: not the old refusal"; cat "$t/err"; exit 1; }
[ ! -f "$R/.pnp/L-x-1.json" ] || { echo "FAIL c: state written"; exit 1; }
echo "ok reserved unit, file absent: refused as before"
echo "pnp reserved: 3 cases pass"
