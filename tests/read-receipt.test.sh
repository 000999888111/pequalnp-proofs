#!/bin/bash
# The read job's receipt (tools/read-receipt.sh), run on synthetic inputs: one outside file, its identity, a check record and
# a PLAIN decision. SURPLUS-READ (1 Dec): a surplus check record (the workflow's own kind for a proof of a checked unit) gets
# its receipt; a surplus record with children, and a record of another head, get none; the kinds that passed before still pass.
#   bash tests/read-receipt.test.sh            (RECEIPT=<path> runs another copy of the script, e.g. the parent's)
set -u
cd "$(dirname "$0")/.." || exit 2
R=${RECEIPT:-tools/read-receipt.sh}
pass=0; failed=0; ok() { pass=$((pass+1)); echo "ok   $1"; }; bad() { failed=$((failed+1)); echo "FAIL $1"; }
command -v jq >/dev/null || { echo "read-receipt: jq is needed"; exit 2; }
W=$(mktemp -d "${TMPDIR:-.}/rr.XXXXXX"); trap 'rm -rf "$W"' EXIT
mkdir -p "$W/in"
f="$W/proof.lean"; printf 'theorem t : True := trivial\n' > "$f"
blob=$(git hash-object "$f"); sha=$(sha256sum "$f" | cut -d' ' -f1); head=$(printf 'head' | sha1sum | cut -d' ' -f1)
path=lean/PEqualNP/Outside/L_meta_45484.lean
printf '%s' "$blob" > "$W/in/pr.blob"; printf '%s' "$head" > "$W/in/pr.head"; printf '%s' "$path" > "$W/in/pr.file"
python3 -I -S tools/read-decision.py --vocab > "$W/vocab.json"
jq -c '{authorized, classes: [], classifier, decision: "PLAIN", nshapes: 0, shapes: []}' "$W/vocab.json" > "$W/d.json"
echo 0 > "$W/st"
h64=$(printf 'x' | sha256sum | cut -d' ' -f1)
record() { # kind children head
  jq -cn --arg k "$1" --argjson c "$2" --arg head "$3" --arg blob "$blob" --arg sha "$sha" --arg path "$path" --arg h "$h64" \
    '{blob: $blob, children: $c, children_sha256: $h, file: $path, file_sha256: $sha, gap: "L-meta-45484", head: $head, kind: $k, last_sha256: $h, manifest_sha256: $h, pr: 76723, statement_sha256: $h, verdict: "ACCEPTED"}'; }
run() { # record
  CHECK_RECORD="$1" PR=76723 GAP=L-meta-45484 GITHUB_RUN_ID=46669377899 GITHUB_RUN_ATTEMPT=1 GITHUB_SHA="$(git rev-parse HEAD)" GITHUB_REPOSITORY=open-goat/pequalnp-proofs \
    bash "$R" "$W/d.json" "$W/st" "$f" "$W/in" "$PWD" 2>/dev/null; }
receipt() { out=$(run "$(record "$2" "$3" "$4")"); case "$out" in "READ-RECEIPT "*) [ "$(printf '%s' "${out#READ-RECEIPT }" | jq -r .check.kind)" = "$2" ] && ok "$1" || bad "$1: a receipt of another kind";; *) bad "$1: $out";; esac; }
none() { out=$(run "$(record "$2" "$3" "$4")"); case "$out" in "READ-JOB: the check record is missing, not ACCEPTED, or names other bytes; no receipt") ok "$1";; *) bad "$1: $out";; esac; }
receipt "a surplus record (the workflow's own kind) gets its receipt (SURPLUS-READ)" surplus 0 "$head"
receipt "a check record gets its receipt, as before" check 0 "$head"
receipt "a reduce record with three children gets its receipt, as before" reduce 3 "$head"
none "a surplus record with children gets none" surplus 1 "$head"
none "a surplus record of another head gets none" surplus 0 "$(printf 'other' | sha1sum | cut -d' ' -f1)"
none "a kind the gate does not name (value) gets none" value 0 "$head"
echo "read-receipt: $pass passed, $failed failed"
[ "$failed" -eq 0 ]
