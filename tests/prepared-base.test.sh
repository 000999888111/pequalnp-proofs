#!/bin/bash
# tests/prepared-base.test.sh: stage 2 of the judge's speed plan, the SPARSE BASE and the PREPARED BASE.
#
# What it holds, on local fixtures only (no network: the workflows' https://github.com/ address is sent to a file://
# folder by url.<base>.insteadOf in a private git config, and the fixture serves filtered fetches):
#   1. base-verify.mjs verify passes on a good tree and refuses a changed byte, a missing file, an extra file, a
#      symlink, a mode change, and a manifest that is not the key's; manifest refuses a symlink; a keyed file changes
#      the key; a write outside the saved folders shows in the snapshot.
#   2. authoritative.yml's check job saves nothing and restores only through the pinned actions/cache/restore, by the
#      exact key, with no restore-keys, the same folders prepare-base.yml saves; the cold steps are today's text byte
#      for byte (only an `if:` line added), and the prepared-base build step is the cold one less its cache get line.
#   3. prepare-base.yml cannot run off the default branch, takes no pull request input, keeps the outside folder out of
#      its tree, carries the base step's tripwire, pins the same action commit and the same elan, and its push filter
#      is the key's own list of files. advisory.yml still stops at its first step (the trust argument rests on it).
#   4. The sparse tree, run with the workflow's own checkout lines: the outside folder is absent; the existence test
#      of today ([ ! -e ]) passes a file that IS on the commit, the new one (on-tree) refuses it; the guard's closure
#      REFUSES a listed outside module on the sparse tree and passes after materialise (transitively); the guard's
#      number check calls a k on the base "free" on the sparse tree and refuses it after materialise.
#
#   bash tests/prepared-base.test.sh        (from the repository root; one line per case and a total)
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
WF="$ROOT/.github/workflows/authoritative.yml"
PB="$ROOT/.github/workflows/prepare-base.yml"
ADV="$ROOT/.github/workflows/advisory.yml"
BV="$ROOT/.github/scripts/base-verify.mjs"
GUARD="$ROOT/.github/scripts/outside-guard.mjs"
T="$ROOT/tests/.prepared-base-work"
rm -rf "$T"; mkdir -p "$T"
trap 'rm -rf "$T"' EXIT
pass=0; failed=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { failed=$((failed + 1)); echo "FAIL $1"; }
check() { local name=$1; shift; if "$@" >/dev/null 2>&1; then ok "$name"; else bad "$name"; fi; }
PIN=0057852bfaa89a56745cba8c7296529d2fc39830
BASE_COMMIT=f2389217c6aba3c08f93be0983d25c031c08e6e8
[ -f "$BV" ] && ok "the verify script exists" || bad "the verify script .github/scripts/base-verify.mjs does not exist"
[ -f "$PB" ] && ok "prepare-base.yml exists" || bad "prepare-base.yml does not exist"
touch "$PB"   # the text checks below read an empty file when it is missing

# ---- the workflows' own text --------------------------------------------------------------------------------
# One step of a job, as written: from its "- name:" line to the line before the next step or job.
step_text() {  # $1 file, $2 the step's name, $3 (optional) which occurrence, default 1; trailing blank lines dropped
  awk -v name="      - name: $2" -v want="${3:-1}" '
    $0 == name { n++; if (n == want) { on = 1; print; next } }
    on && (/^      - name: / || /^  [a-z]/ || (/^      # / && blanks > 0)) { exit }
    on && $0 == "" { blanks++; next }
    on { while (blanks > 0) { print ""; blanks-- } print }' "$1"
}
run_text() { step_text "$@" | awk 'f { print } /^        run: \|$/ { f = 1 }'; }   # the run block of a step
job_text() {  # $1 file, $2 job name: the job's lines
  awk -v j="  $2:" '$0 == j { on = 1; print; next } on && /^  [a-z][a-z_-]*:$/ { exit } on { print }' "$1"
}
job_text "$WF" check > "$T/check.job"; job_text "$WF" read > "$T/read.job"
[ -s "$T/check.job" ] && [ -s "$T/read.job" ] && ok "both jobs of authoritative.yml found" || bad "the jobs of authoritative.yml were not found"

# (2) restore only, pinned, exact key, no restore-keys, same folders as the save
grep -q 'actions/cache/save' "$WF" && bad "authoritative.yml names actions/cache/save" || ok "authoritative.yml never saves to the cache"
grep -Eq 'uses: *actions/cache@' "$WF" && bad "authoritative.yml uses the full cache action (its post step saves)" || ok "authoritative.yml does not use the full cache action (which saves in a post step)"
grep -q 'restore-keys' "$WF" "$PB" && bad "a restore-keys line is present" || ok "no restore-keys anywhere: only the exact key restores"
uses=$(grep -E '^ +uses: ' "$WF" | sed 's/^ *//')
[ "$uses" = "uses: actions/cache/restore@$PIN # v4.3.0" ] && ok "the check job's one action is actions/cache/restore at the pinned commit $PIN" || bad "the actions of authoritative.yml are not exactly the pinned restore: [$uses]"
grep -q "actions/cache/restore@$PIN" "$T/check.job" && ok "the restore is in the check job" || bad "the restore is not in the check job"
grep -q 'actions/cache' "$T/read.job" && bad "the read job touches the cache" || ok "the read job touches no cache"
restore=$(step_text "$WF" 'Restore the prepared base (restore only, the exact key)')
printf '%s\n' "$restore" | grep -qx '          key: \${{ steps.basekey.outputs.key }}' && ok "the restore's key is the computed key and nothing else" || bad "the restore's key line is not the computed key"
paths_of() { printf '%s\n' "$1" | awk '/^          path: \|$/ { f = 1; next } f && /^            / { sub(/^ +/, ""); print; next } f { exit }'; }
want_paths=$(printf '/opt/pnp/elan\n/opt/pnp/base/lean/.lake\n/opt/pnp/pnp-base.manifest')
[ "$(paths_of "$restore")" = "$want_paths" ] && ok "the restore's folders: elan, lean/.lake, the manifest" || bad "the restore's folders are not the three: [$(paths_of "$restore")]"
save=$(step_text "$PB" 'Save the prepared base')
lookup=$(step_text "$PB" 'Is there an entry for this key already')
[ "$(paths_of "$save")" = "$want_paths" ] && [ "$(paths_of "$lookup")" = "$want_paths" ] && ok "prepare-base saves (and looks up) the same three folders in the same order" || bad "prepare-base's folders differ from the restore's"
printf '%s\n' "$save" | grep -q "uses: actions/cache/save@$PIN # v4.3.0" && printf '%s\n' "$lookup" | grep -q "uses: actions/cache/restore@$PIN # v4.3.0" \
  && ok "prepare-base pins the same action commit" || bad "prepare-base does not pin $PIN"
other=$(grep -E '^ +uses: ' "$PB" | grep -cv "@$PIN # v4.3.0")
[ "$other" = 0 ] && ok "prepare-base uses no other action" || bad "prepare-base uses $other other action(s)"

# (2) the cold steps are today's, byte for byte; the prepared-base build step is the cold one less its cache get
git -C "$ROOT" cat-file -e "$BASE_COMMIT:.github/workflows/authoritative.yml" 2>/dev/null \
  && git -C "$ROOT" show "$BASE_COMMIT:.github/workflows/authoritative.yml" > "$T/old.yml" || : > "$T/old.yml"
# The sha256 of each step's text at $BASE_COMMIT, for a clone without that commit (the git comparison runs when it has it).
COLD_INSTALL_SHA=46c17b123e5701d38b4e2976b13ca6c925d1f9ac2d2a2bb14b5a6e8acd20c1ae
COLD_BUILD_SHA=276e532c612a866cb81bcbbf63c061441b4a0cbf7ae306fdcd4962b9a450cb1a
sha() { node -e 'process.stdout.write(require("crypto").createHash("sha256").update(require("fs").readFileSync(0)).digest("hex"))'; }
for s in 'Install the pinned Lean toolchain' 'Fetch the prebuilt Mathlib and build the trusted parts'; do
  new=$(step_text "$WF" "$s" | grep -vx "        if: steps.verify.outputs.ok != 'yes'")
  newif=$(step_text "$WF" "$s" | grep -cx "        if: steps.verify.outputs.ok != 'yes'")
  case "$s" in Install*) want_h=$COLD_INSTALL_SHA ;; *) want_h=$COLD_BUILD_SHA ;; esac
  h=$(printf '%s\n' "$new" | sha)
  [ "$h" = "$want_h" ] && [ "$newif" = 1 ] && ok "cold step \"$s\": today's text byte for byte ($(printf '%s\n' "$new" | wc -l | tr -d ' ') lines, sha256 $(printf '%s' "$h" | cut -c1-16)), one if: line added" \
    || bad "cold step \"$s\": not today's text (sha256 $h, if lines $newif)"
  if [ -s "$T/old.yml" ]; then
    [ "$new" = "$(step_text "$T/old.yml" "$s")" ] && ok "  and the same as $BASE_COMMIT's step, compared as text" || bad "  differs from $BASE_COMMIT's step as text"
  fi
done
cold_run=$(run_text "$WF" 'Fetch the prebuilt Mathlib and build the trusted parts')
hot_run=$(run_text "$WF" 'Build the trusted parts on the verified prepared base')
[ -n "$hot_run" ] && [ "$(printf '%s\n' "$cold_run" | grep -vx '          "$TC_BIN/lake" exe cache get')" = "$hot_run" ] \
  && [ "$(printf '%s\n' "$cold_run" | grep -cx '          "$TC_BIN/lake" exe cache get')" = 1 ] \
  && ok "the prepared-base build step is the cold step's run text less its one cache get line" || bad "the prepared-base build step is not the cold step less its cache get"
step_text "$WF" 'Build the trusted parts on the verified prepared base' | grep -qx "        if: steps.verify.outputs.ok == 'yes'" \
  && ok "the prepared-base build runs only on ok == yes" || bad "the prepared-base build step's condition is wrong"
# the order: key, restore, verify, then install / build, all after the guard steps
order=$(grep -n -E "^      - name: (The posted statement for the gap, and the import rule|The prepared base's key|Restore the prepared base|Verify the prepared base|Install the pinned Lean toolchain|Fetch the prebuilt Mathlib|Build the trusted parts on the verified|Swap space)" "$T/check.job" | cut -d: -f1 | tr '\n' ' ')
sorted=$(printf '%s\n' $order | sort -n | tr '\n' ' ')
[ "$(printf '%s\n' $order | grep -c .)" = 8 ] && [ "$order" = "$sorted" ] && ok "the check job's steps in order: guards, key, restore, verify, cold install, cold build, prepared build, swap" || bad "the check job's step order: [$order]"

# (3) prepare-base.yml: the default branch only, no pull request input, no outside folder, the tripwire
on_block=$(awk '/^on:$/ { f = 1; next } f && /^[a-z]/ { exit } f { print }' "$PB")
events=$(printf '%s\n' "$on_block" | grep -E '^  [a-z_]+:' | sed 's/:.*//; s/^ *//' | tr '\n' ' ')
[ "$events" = "push schedule workflow_dispatch " ] && ok "prepare-base's events: push, schedule, workflow_dispatch only" || bad "prepare-base's events: [$events]"
printf '%s\n' "$on_block" | grep -qx '    branches: \[main\]' && ok "its push is the main branch's only" || bad "its push is not limited to main"
grep -Eq 'inputs:|pull_request|head_ref|github\.event\.pull|inputs\.' "$PB" && bad "prepare-base names an input or a pull request" || ok "prepare-base has no input and names no pull request"
grep -qx '          \[ "$GITHUB_REF" = "refs/heads/$DEFAULT_BRANCH" \] || { echo "REFUSED: start this run from $DEFAULT_BRANCH"; exit 1; }' "$PB" \
  && [ "$(step_text "$PB" 'Refuse a run from another branch' | grep -c GITHUB_REF)" = 1 ] && ok "its first step refuses any ref but the default branch (authoritative's line)" || bad "prepare-base has no ref check of authoritative's form"
[ "$(grep -m1 -E '^      - name: ' "$PB")" = "      - name: Refuse a run from another branch" ] && ok "the ref check is the first step" || bad "the ref check is not the first step"
grep -q "sparse-checkout set --no-cone '/\*' '!/lean/PEqualNP/Outside/'" "$PB" && grep -q '\[ ! -e "$W/base/lean/PEqualNP/Outside" \] || { echo "FAULT' "$PB" \
  && ok "prepare-base's tree leaves the outside folder out, and checks it" || bad "prepare-base's tree may hold the outside folder"
trip='          if [ -n "$(find .lake/build/lib/lean/PEqualNP/Outside .lake/build/ir/PEqualNP/Outside -type f 2>/dev/null | head -n 1)" ]; then'
grep -qxF "$trip" "$PB" && grep -qxF "$trip" "$WF" && ok "prepare-base carries the base step's tripwire, the same line" || bad "the tripwire line is missing from prepare-base"
for k in ELAN_VERSION ELAN_SHA256; do
  a=$(grep -m1 -E "^      $k: " "$WF"); b=$(grep -m1 -E "^      $k: " "$PB")
  [ -n "$a" ] && [ "$a" = "$b" ] && ok "the same $k in both workflows" || bad "$k differs: [$a] [$b]"
done
keyed=$(node --input-type=module -e "import { KEYED } from '$BV'; console.log(KEYED.map((p) => p === 'lean/PEqualNP/Defs' ? 'lean/PEqualNP/Defs/**' : p).join('\n'))" 2>/dev/null)
filter=$(printf '%s\n' "$on_block" | awk '/^    paths:$/ { f = 1; next } f && /^      - / { sub(/^      - /, ""); print; next } f { exit }')
[ -n "$keyed" ] && [ "$keyed" = "$filter" ] && ok "prepare-base's push filter is the key's own list of files ($(printf '%s\n' "$keyed" | wc -l | tr -d ' '))" || bad "the push filter and the key's list differ"
step_text "$ADV" 'Not run' | grep -qx '          exit 1' && [ "$(grep -m1 -E '^      - name: ' "$ADV")" = "      - name: Not run" ] \
  && ok "advisory.yml still stops at its first step (it would run a pull request's tree in main's scope)" || bad "advisory.yml no longer stops at its first step: the trust argument must be read again"
grep -q '\[ ! -e "$W/base/$(cat "$W/in/pr.file")" \]' "$WF" && bad "the folder test of today is still in the workflow" || ok "the folder test of today is gone from the workflow"

# ---- (1) the verify script on a fixture -----------------------------------------------------------------------
export GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 HOME="$T/home"
export GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=fixture@example.invalid GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=fixture@example.invalid
export GIT_AUTHOR_DATE='2026-11-30T00:00:00Z' GIT_COMMITTER_DATE='2026-11-30T00:00:00Z'
mkdir -p "$HOME" "$T/srv/o"
printf '[url "file://%s/srv/"]\n\tinsteadOf = https://github.com/\n[protocol]\n\tversion = 2\n[init]\n\tdefaultBranch = main\n' "$T" > "$T/gitconfig"
export GIT_CONFIG_GLOBAL="$T/gitconfig"
export RUNNER_OS=Linux RUNNER_ARCH=X64 ImageOS=ubuntu24 ELAN_VERSION=v4.4.0 ELAN_SHA256=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2
umask 022

# The served repository: a few base files, the definitions root, and an outside folder.
S="$T/src"; mkdir -p "$S/lean/PEqualNP/Defs" "$S/lean/PEqualNP/Outside" "$S/tools/bin" "$S/.github/scripts"
printf 'leanprover/lean4:v4.36.0\n' > "$S/lean/lean-toolchain"; printf '{"version": "1.3.0"}\n' > "$S/lean/lake-manifest.json"
printf 'name = "pequalnp"\n' > "$S/lean/lakefile.toml"; printf 'import Lean\n' > "$S/lean/CheckLemma.lean"
printf 'import PEqualNP.Defs.Base\n' > "$S/lean/PEqualNP/Defs.lean"; printf 'import Mathlib\n' > "$S/lean/PEqualNP/Defs/Base.lean"
printf 'import Mathlib\n' > "$S/lean/PEqualNP/Library.lean"
printf '#!/bin/sh\n' > "$S/tools/bin/lake"; printf '#!/bin/sh\n' > "$S/tools/build.sh"
printf 'import Mathlib\nimport PEqualNP.Outside.L_b\n\ntheorem t_a : True := trivial\n' > "$S/lean/PEqualNP/Outside/L_a.lean"
printf 'import Mathlib\n\ntheorem t_b : True := trivial\n' > "$S/lean/PEqualNP/Outside/L_b.lean"
printf 'import Mathlib\n\ntheorem t_c : True := trivial\n' > "$S/lean/PEqualNP/Outside/L_c.lean"
for n in R_x_y_1 R_x_y_2 R_x_1; do printf 'import Mathlib\n\ntheorem t : True := trivial\n' > "$S/lean/PEqualNP/Outside/$n.lean"; done
# A stem past the limit (260 files on the base) and a file naming 300 modules that are not on the base.
for k in $(seq 1 260); do printf 'import Mathlib\n\ntheorem t : True := trivial\n' > "$S/lean/PEqualNP/Outside/R_big_$k.lean"; done
{ printf 'import Mathlib\nimport PEqualNP.Outside.L_b\n\n'; for k in $(seq 1 300); do printf -- '-- PEqualNP.Outside.L_ghost_%s\n' "$k"; done; printf 'theorem t_e : True := trivial\n'; } > "$S/lean/PEqualNP/Outside/L_e.lean"
git -C "$S" init -q; git -C "$S" add -A; git -C "$S" commit -qm base
git clone -q --bare "$S" "$T/srv/o/r.git"; git -C "$T/srv/o/r.git" config uploadpack.allowFilter true
SHA1=$(git -C "$S" rev-parse HEAD)

# The workflow's own checkout lines (check job), run here as written.
step_text "$WF" 'Check out the BASE only (plain git, no stored credentials)' 1 | awk 'f { print substr($0, 11) } /^        run: \|$/ { f = 1 }' > "$T/checkout.block"
step_text "$WF" 'Check out the BASE only (plain git, no stored credentials)' 2 | awk 'f { print substr($0, 11) } /^        run: \|$/ { f = 1 }' > "$T/checkout-read.block"
co() { ( W=$1 GITHUB_REPOSITORY=o/r GITHUB_SHA=$2; mkdir -p "$W"; source "$T/checkout.block" ) > "$1.co.out" 2>&1; }
co "$T/w" "$SHA1" && ok "the check job's checkout lines run on the fixture ($(tail -n 1 "$T/w.co.out"))" || bad "the checkout lines failed: $(tr '\n' ' ' < "$T/w.co.out")"
( W="$T/wr" GITHUB_REPOSITORY=o/r GITHUB_SHA=$SHA1; mkdir -p "$W"; source "$T/checkout-read.block" ) > "$T/wr.out" 2>&1 && [ ! -e "$T/wr/base/lean/PEqualNP/Outside" ] && [ -f "$T/wr/base/tools/build.sh" ] \
  && ok "the read job's checkout lines: sparse too" || bad "the read job's checkout lines: $(tr '\n' ' ' < "$T/wr.out")"
B="$T/w/base"
[ ! -e "$B/lean/PEqualNP/Outside" ] && [ -f "$B/lean/PEqualNP/Defs/Base.lean" ] && [ -f "$B/lean/lean-toolchain" ] \
  && ok "sparse: the outside folder is absent, the rest is there" || bad "sparse: the tree is not as it should be"

# the key
W="$T/w" node "$BV" key "$B" > "$T/key.out" 2>&1; KEY=$(tail -n 1 "$T/key.out")
printf '%s' "$KEY" | grep -Eqx 'pnp-base-v1-[0-9a-f]{64}' && grep -q '^tree 100644 blob [0-9a-f]* lean/PEqualNP/Defs/Base.lean$' "$T/key.out" \
  && ok "the key: $(printf '%s' "$KEY" | cut -c1-24)..., material names the definitions root's files" || bad "the key: $(tr '\n' ' ' < "$T/key.out")"
grep -q 'Outside' "$T/key.out" && bad "the key material names an outside file" || ok "the key material names no outside file"
K2=$(W="$T/w" ELAN_VERSION=v4.4.1 node "$BV" key "$B" 2>/dev/null | tail -n 1); [ "$K2" != "$KEY" ] && ok "another elan, another key" || bad "the elan version is not in the key"
K3=$(W=/opt/elsewhere node "$BV" key "$B" 2>/dev/null | tail -n 1); [ "$K3" != "$KEY" ] && ok "another W, another key" || bad "W is not in the key"
printf 'import Mathlib\n-- changed\n' > "$S/lean/PEqualNP/Defs/Base.lean"; git -C "$S" commit -qam defs; git -C "$S" push -q "$T/srv/o/r.git" HEAD:main 2>/dev/null || git -C "$T/srv/o/r.git" fetch -q "$S" "+HEAD:refs/heads/main"
SHA2=$(git -C "$S" rev-parse HEAD)
co "$T/w2" "$SHA2"; K4=$(W="$T/w" node "$BV" key "$T/w2/base" 2>/dev/null | tail -n 1)
[ -n "$K4" ] && [ "$K4" != "$KEY" ] && ok "a changed file of the definitions root, another key" || bad "a definitions file is not in the key"
printf 'import Mathlib\n-- a library change\n' > "$S/lean/PEqualNP/Library.lean"; printf 'x\n' > "$S/lean/PEqualNP/Outside/L_d.lean"; git -C "$S" add -A; git -C "$S" commit -qm lib
git -C "$T/srv/o/r.git" fetch -q "$S" "+HEAD:refs/heads/main"; co "$T/w3" "$(git -C "$S" rev-parse HEAD)"
K5=$(W="$T/w" node "$BV" key "$T/w3/base" 2>/dev/null | tail -n 1)
[ "$K5" = "$K4" ] && ok "a change outside the keyed files (a library file, an outside file) keeps the key" || bad "an unkeyed change moved the key"

# the manifest and the verify
R1="$T/w/elan"; R2="$T/w/base/lean/.lake"; M="$T/w/pnp-base.manifest"
mkdir -p "$R1/bin" "$R1/toolchains/tc/bin" "$R2/packages/mathlib/.lake/build/lib/lean/Mathlib" "$R2/build/lib/lean/PEqualNP/Defs"
printf 'elan\n' > "$R1/bin/elan"; chmod 755 "$R1/bin/elan"; printf 'lake\n' > "$R1/toolchains/tc/bin/lake"; chmod 755 "$R1/toolchains/tc/bin/lake"
head -c 300000 /dev/urandom > "$R2/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
for i in 1 2 3 4 5 6 7 8 9; do printf 'olean %s\n' "$i" > "$R2/packages/mathlib/.lake/build/lib/lean/Mathlib/M$i.olean"; done
printf 'defs\n' > "$R2/build/lib/lean/PEqualNP/Defs/Base.olean"
vrun() { node "$BV" verify "$1" "$M" "$R1" "$R2" 2>&1 | tail -n 1; }
out=$(node "$BV" manifest "$KEY" "$M" "$R1" "$R2" 2>&1); [ $? -eq 0 ] && ok "manifest: $out" || bad "manifest: $out"
head -n 2 "$M" | tail -n 1 | grep -qx "key $KEY" && ok "the manifest's header names its key" || bad "the manifest names no key"
out=$(vrun "$KEY"); case "$out" in "BASE VERIFIED: "*) ok "verify passes on the good tree: $out" ;; *) bad "verify on the good tree: $out" ;; esac
expect_no() {  # $1 name, $2 the key to verify with; the tree is spoiled by the caller and restored after
  local out; out=$(vrun "$2"); node "$BV" verify "$2" "$M" "$R1" "$R2" >/dev/null 2>&1; local rc=$?
  case "$out" in "BASE UNVERIFIED: "*) [ $rc -ne 0 ] && ok "$1: refused ($(printf '%s' "$out" | cut -c1-110))" || bad "$1: printed UNVERIFIED but exit 0" ;; *) bad "$1: not refused: $out" ;; esac
}
F1="$R2/packages/mathlib/.lake/build/lib/lean/Mathlib/M3.olean"; cp -p "$F1" "$T/save"
printf 'olean X\n' > "$F1"; expect_no "a changed byte (same size)" "$KEY"; cp -p "$T/save" "$F1"
rm "$F1"; expect_no "a missing file" "$KEY"; cp -p "$T/save" "$F1"
printf 'new\n' > "$R2/build/lib/lean/PEqualNP/extra.olean"; expect_no "an extra file" "$KEY"; rm "$R2/build/lib/lean/PEqualNP/extra.olean"
mkdir "$R1/extra-dir"; expect_no "an extra folder" "$KEY"; rmdir "$R1/extra-dir"
cp -p "$F1" "$T/w/target"; rm "$F1"; ln -s "$T/w/target" "$F1"; expect_no "a symlink in place of a file (same bytes)" "$KEY"
out=$(node "$BV" manifest "$KEY" "$T/m2" "$R1" "$R2" 2>&1); [ $? -ne 0 ] && [ ! -e "$T/m2" ] && ok "manifest refuses a symlink: $out" || bad "manifest wrote a manifest over a symlink: $out"
rm "$F1" "$T/w/target"; cp -p "$T/save" "$F1"
chmod 600 "$F1"; expect_no "a mode change (0644 to 0600)" "$KEY"; chmod 644 "$F1"
chmod 664 "$F1"; expect_no "a mode change (group-writable)" "$KEY"; chmod 644 "$F1"
chmod 4755 "$R1/bin/elan" 2>/dev/null && { expect_no "a set-id bit" "$KEY"; }; chmod 755 "$R1/bin/elan"
OTHERKEY=pnp-base-v1-$(printf 'another' | shasum -a 256 | cut -d' ' -f1)
expect_no "a manifest that is not the key's (verified with another key)" "$OTHERKEY"
mv "$M" "$T/m.keep"; expect_no "no manifest restored" "$KEY"; mv "$T/m.keep" "$M"
out=$(vrun "$KEY"); case "$out" in "BASE VERIFIED: "*) ok "after every spoil was undone, verify passes again" ;; *) bad "the fixture did not come back: $out" ;; esac
# SYMLINKS (the Lean toolchain ships them; prepare-base run 46433062805, 13:59Z): a RELATIVE link that stays inside its
# root is kept with its target; another target, or a link that climbs out of its root, is refused.
ln -s lake "$R1/toolchains/tc/bin/lake-link"
out=$(node "$BV" manifest "$KEY" "$M" "$R1" "$R2" 2>&1); [ $? -eq 0 ] && grep -q '^l ---- - "lake" ' "$M" && ok "a relative symlink inside its root is kept, with its target ($out)" || bad "a relative in-root symlink was refused: $out"
out=$(vrun "$KEY"); case "$out" in "BASE VERIFIED: "*) ok "  and verify passes with it" ;; *) bad "  verify with an in-root symlink: $out" ;; esac
rm "$R1/toolchains/tc/bin/lake-link"; ln -s ../../../bin/elan "$R1/toolchains/tc/bin/lake-link"; expect_no "the same symlink retargeted (still inside the root)" "$KEY"
printf "outside\n" > "$T/w/outside.txt"; rm "$R1/toolchains/tc/bin/lake-link"; ln -s ../../../../outside.txt "$R1/toolchains/tc/bin/lake-link"   # elan/toolchains/tc/bin -> 4 up is W, outside the root
out=$(node "$BV" manifest "$KEY" "$T/m-esc" "$R1" "$R2" 2>&1); [ $? -ne 0 ] && [ ! -e "$T/m-esc" ] && printf '%s' "$out" | grep -q 'points outside its root' && ok "a relative symlink that climbs out of its root is refused ($(printf '%s' "$out" | cut -c1-70))" || bad "an escaping symlink was not refused: $out"
rm "$R1/toolchains/tc/bin/lake-link"; ln -s lake "$R1/toolchains/tc/bin/lake-link"
out=$(vrun "$KEY"); case "$out" in "BASE VERIFIED: "*) ok "  and with the original link put back, verify passes again" ;; *) bad "  the in-root link did not come back: $out" ;; esac
# A CHAIN that escapes as the kernel resolves it, though each lexical resolve stays inside (pnp red's case).
mkdir -p "$R1/chain/a"; ln -s .. "$R1/chain/a/s"; ln -s a/s/../.. "$R1/chain/x"
out=$(node "$BV" manifest "$KEY" "$T/m-chain" "$R1" "$R2" 2>&1); [ $? -ne 0 ] && [ ! -e "$T/m-chain" ] && printf '%s' "$out" | grep -q 'points outside its root' \
  && ok "a chain of links that escapes only as the kernel resolves it is refused ($(printf '%s' "$out" | cut -c1-60))" || bad "the escaping chain was kept: $out"
rm -rf "$R1/chain"
ln -s no-such-file "$R1/toolchains/tc/bin/dangling"
out=$(node "$BV" manifest "$KEY" "$T/m-dang" "$R1" "$R2" 2>&1); [ $? -ne 0 ] && printf '%s' "$out" | grep -q 'does not resolve' && ok "a link whose target does not exist is refused" || bad "a dangling link was kept: $out"
rm "$R1/toolchains/tc/bin/dangling"
out=$(vrun "$KEY"); case "$out" in "BASE VERIFIED: "*) ok "  the fixture is whole again" ;; *) bad "  the fixture did not come back after the chain cases: $out" ;; esac
# A loop of two links: refused, never followed forever.
ln -s loop-b "$R1/toolchains/tc/bin/loop-a"; ln -s loop-a "$R1/toolchains/tc/bin/loop-b"
out=$(node "$BV" manifest "$KEY" "$T/m-loop" "$R1" "$R2" 2>&1); [ $? -ne 0 ] && printf '%s' "$out" | grep -q 'does not resolve' && ok "a loop of two links is refused" || bad "a loop of links was kept: $out"
rm "$R1/toolchains/tc/bin/loop-a" "$R1/toolchains/tc/bin/loop-b"
# A target that is not UTF-8 (raw bytes), when the filesystem lets one be made.
if ln -s "$(printf 'lib\377')" "$R1/toolchains/tc/bin/bad-utf8" 2>/dev/null; then
  out=$(node "$BV" manifest "$KEY" "$T/m-utf8" "$R1" "$R2" 2>&1); [ $? -ne 0 ] && printf '%s' "$out" | grep -qE 'not UTF-8|does not resolve' && ok "a link whose target bytes are not UTF-8 is refused ($(printf '%s' "$out" | cut -c18-60))" || bad "a non-UTF-8 link target was kept: $out"
  rm "$R1/toolchains/tc/bin/bad-utf8"
else ok "a link with a non-UTF-8 target cannot be made on this filesystem: case not run here"; fi
# THE CASE THAT FAILED ON THE RUNNER: a library link of the toolchain (lib/libLLVM.so -> libLLVM-23.so) is kept and verifies.
mkdir -p "$R1/toolchains/tc/lib"; printf 'llvm\n' > "$R1/toolchains/tc/lib/libLLVM-23.so"; ln -s libLLVM-23.so "$R1/toolchains/tc/lib/libLLVM.so"
out=$(node "$BV" manifest "$KEY" "$M" "$R1" "$R2" 2>&1); [ $? -eq 0 ] && grep -q '^l ---- - "libLLVM-23.so" ' "$M" && ok "the toolchain's library link (libLLVM.so -> libLLVM-23.so) is kept ($out)" || bad "the library link was refused: $out"
out=$(vrun "$KEY"); case "$out" in "BASE VERIFIED: "*) ok "  and verifies" ;; *) bad "  the library link does not verify: $out" ;; esac
# the snapshot: a restore that writes outside the saved folders
node "$BV" snapshot "$T/s1" "$T/w" "$R1" "$R2" "$M" >/dev/null 2>&1
cp -p "$B/tools/build.sh" "$T/build.sh.keep"
printf 'x\n' >> "$B/tools/build.sh"; node "$BV" snapshot "$T/s2" "$T/w" "$R1" "$R2" "$M" >/dev/null 2>&1
cp -p "$T/build.sh.keep" "$B/tools/build.sh"
printf 'y\n' >> "$R2/build/lib/lean/PEqualNP/Defs/Base.olean"; node "$BV" snapshot "$T/s3" "$T/w" "$R1" "$R2" "$M" >/dev/null 2>&1
! cmp -s "$T/s1" "$T/s2" && cmp -s "$T/s1" "$T/s3" && ok "the snapshot sees a write outside the saved folders (a base file), and not one inside them" || bad "the snapshot does not tell a write outside the saved folders"
printf 'defs\n' > "$R2/build/lib/lean/PEqualNP/Defs/Base.olean"
# project-only
mkdir -p "$R2/build/bin" "$R2/build/ir/PEqualNP/Defs"; printf 'x\n' > "$R2/build/bin/checklemma"; printf 'x\n' > "$R2/build/ir/PEqualNP/Defs.c"; printf 'x\n' > "$R2/build/lib/lean/CheckLemma.olean"
node "$BV" project-only "$T/w/base/lean" >/dev/null 2>&1 && ok "project-only: checklemma and the definitions root pass" || bad "project-only refused a clean build folder"
mkdir -p "$R2/build/lib/lean/PEqualNP/Library"; printf 'x\n' > "$R2/build/lib/lean/PEqualNP/Library/X.olean"
node "$BV" project-only "$T/w/base/lean" >/dev/null 2>&1 && bad "project-only passed a library module's output" || ok "project-only refuses an output the key does not cover"
rm -rf "$R2/build/lib/lean/PEqualNP/Library"

# ---- (4) the sparse tree's reads of the outside folder ------------------------------------------------------------
# (a) existence: today's folder test passes a file that IS on the commit; on-tree refuses it.
EX=lean/PEqualNP/Outside/L_c.lean
[ ! -e "$B/$EX" ] && ok "BEFORE: today's test [ ! -e base/file ] passes L_c.lean on the sparse tree, though the commit holds it" || bad "the naive test did not pass (is the tree sparse?)"
[ "$(node "$BV" on-tree "$B" "$EX")" = present ] && ok "AFTER: on-tree says present for L_c.lean: the run is REFUSED (the file already exists in the base)" || bad "on-tree did not find L_c.lean on the commit"
[ "$(node "$BV" on-tree "$B" lean/PEqualNP/Outside/L_new.lean)" = absent ] && ok "AFTER: on-tree says absent for a new file" || bad "on-tree did not say absent for a new file"
# the workflow's own lines for it, run as written on both answers (the fixture's base gets this tree's script)
mkdir -p "$B/.github/scripts"; cp "$BV" "$B/.github/scripts/base-verify.mjs"
blk=$(awk '/^          if \[ "\$KIND" != surplus \]; then$/ { f = 1 } f { print substr($0, 11) } f && /^          fi$/ { exit }' "$WF")
for f in "$EX:REFUSED: the file already exists in the base" "lean/PEqualNP/Outside/L_new.lean:PASSED"; do
  file=${f%%:*}; want=${f#*:}; mkdir -p "$T/w/in"; printf '%s\n' "$file" > "$T/w/in/pr.file"
  got=$( ( set -eu; W="$T/w" KIND=; eval "$blk"; echo PASSED ) 2>&1 | tail -n 1)
  [ "$got" = "$want" ] && ok "the workflow's existence lines on $file: $got" || bad "the workflow's existence lines on $file: [$got]"
done
got=$( ( set -eu; W="$T/w" KIND=surplus; printf '%s\n' "$EX" > "$T/w/in/pr.file"; eval "$blk"; echo PASSED ) 2>&1 | tail -n 1)
[ "$got" = PASSED ] && ok "a surplus run is not asked (as today)" || bad "a surplus run was refused: $got"

# (b) closure: on the sparse tree the guard refuses a listed outside module; after materialise it passes, transitively.
cp -r "$T/w/base" "$T/sp-closure"   # a fresh sparse copy (git state included)
printf '["PEqualNP.Outside.L_a"]' > "$T/imports.json"; mkdir -p "$T/cin"
out=$(node "$GUARD" closure "$T/sp-closure" "$T/imports.json" lean/PEqualNP/Outside/L_z.lean "$T/cin" check 2>&1)
printf '%s\n' "$out" | grep -q '^REFUSED: .*PEqualNP.Outside.L_a, which is not a plain file of the base tree' \
  && ok "BEFORE: on the sparse tree the guard's closure REFUSES a listed outside module ($(printf '%s\n' "$out" | head -n 1 | cut -c1-90))" || bad "the closure did not refuse on the sparse tree: $out"
out=$(node "$BV" materialise "$T/sp-closure" listed "$T/imports.json" 2>&1)
[ $? -eq 0 ] && ok "materialise listed: $out" || bad "materialise listed: $out"
out=$(node "$GUARD" closure "$T/sp-closure" "$T/imports.json" lean/PEqualNP/Outside/L_z.lean "$T/cin" check 2>&1)
[ "$(printf '%s\n' "$out" | tail -n 1)" = "GUARD OK: closure" ] && [ "$(tr '\n' ' ' < "$T/cin/outside-imports.txt")" = "PEqualNP.Outside.L_a PEqualNP.Outside.L_b " ] \
  && ok "AFTER: the closure passes and lists L_a and the L_b it imports (outside-imports: $(tr '\n' ' ' < "$T/cin/outside-imports.txt"))" || bad "the closure after materialise: $out"
ls "$T/sp-closure/lean/PEqualNP/Outside" | tr '\n' ' ' | grep -qx 'L_a.lean L_b.lean ' && ok "only L_a and L_b were checked out" || bad "materialise checked out: $(ls "$T/sp-closure/lean/PEqualNP/Outside" | tr '\n' ' ')"
out=$(node "$GUARD" closure "$T/w3/base" "$T/imports.json" lean/PEqualNP/Outside/L_z.lean "$T/cin" check 2>&1 | tail -n 1)
# the full-tree answer is the same as the materialised one (control: a non-sparse checkout of the same commit)
git clone -q "$T/srv/o/r.git" "$T/full" 2>/dev/null; git -C "$T/full" checkout -q "$SHA1" 2>/dev/null
mkdir -p "$T/fin"; out=$(node "$GUARD" closure "$T/full" "$T/imports.json" lean/PEqualNP/Outside/L_z.lean "$T/fin" check 2>&1 | tail -n 1)
cmp -s "$T/fin/outside-imports.txt" "$T/cin/outside-imports.txt" && cmp -s "$T/fin/base-imports.txt" "$T/cin/base-imports.txt" && [ "$out" = "GUARD OK: closure" ] \
  && ok "control: a full checkout of the same commit gives the same lists" || bad "the full checkout's lists differ from the sparse one's"
printf '["PEqualNP.Outside.L_missing"]' > "$T/imports2.json"; node "$BV" materialise "$T/sp-closure" listed "$T/imports2.json" >/dev/null 2>&1
out=$(node "$GUARD" closure "$T/sp-closure" "$T/imports2.json" lean/PEqualNP/Outside/L_z.lean "$T/cin" check 2>&1 | head -n 1)
out2=$(node "$GUARD" closure "$T/full" "$T/imports2.json" lean/PEqualNP/Outside/L_z.lean "$T/fin" check 2>&1 | head -n 1)
[ "$out" = "$out2" ] && case "$out" in REFUSED*) true ;; *) false ;; esac && ok "a listed module not on the base: the same refusal as on the full tree" || bad "not-on-base: [$out] vs [$out2]"

# (c) number: on the sparse tree a k already on the base is called free; after materialise it is refused.
cp -r "$T/w/base" "$T/sp-number"; printf '[]' > "$T/open.json"
RF=lean/PEqualNP/Outside/R_x_y_1.lean
out=$(node "$GUARD" number "$RF" "$T/sp-number" "$T/open.json" 7 2>&1)
[ "$(printf '%s\n' "$out" | tail -n 1)" = "GUARD OK: number" ] && ok "BEFORE: on the sparse tree the number check calls k=1 free, though R_x_y_1 is on the base ($(printf '%s\n' "$out" | head -n 1))" || bad "the number check on the sparse tree: $out"
out=$(node "$BV" materialise "$T/sp-number" stem "$RF" 2>&1); [ $? -eq 0 ] && ok "materialise stem: $out" || bad "materialise stem: $out"
ls "$T/sp-number/lean/PEqualNP/Outside" | tr '\n' ' ' | grep -qx 'R_x_y_1.lean R_x_y_2.lean ' && ok "only the stem's files were checked out (R_x_1 is another stem)" || bad "the stem materialised: $(ls "$T/sp-number/lean/PEqualNP/Outside" | tr '\n' ' ')"
out=$(node "$GUARD" number "$RF" "$T/sp-number" "$T/open.json" 7 2>&1)
out2=$(node "$GUARD" number "$RF" "$T/full" "$T/open.json" 7 2>&1)
case "$out" in REFUSED*) [ "$out" = "$out2" ] && ok "AFTER: refused as on the full tree ($(printf '%s\n' "$out" | head -n 1 | cut -c1-100))" || bad "after materialise the refusal differs from the full tree's: [$out] [$out2]" ;; *) bad "AFTER: the number check still passes: $out" ;; esac
# the workflow calls materialise before the guard reads, in both places
ln_of() { grep -n -F -- "$1" "$T/check.job" | head -n 1 | cut -d: -f1; }
a=$(ln_of 'base-verify.mjs" materialise "$W/base" stem'); b=$(ln_of 'guard number "$(cat "$W/in/pr.file")"')
c=$(ln_of 'base-verify.mjs" materialise "$W/base" listed'); d=$(ln_of 'guard closure "$W/base"')
[ -n "$a" ] && [ -n "$b" ] && [ "$a" -lt "$b" ] && [ -n "$c" ] && [ -n "$d" ] && [ "$c" -lt "$d" ] \
  && ok "the check job materialises before the guard's number check (line $a < $b) and before its closure ($c < $d)" || bad "the materialise calls are missing or after the guard's reads"

# (d) no lazy fetch in the checker step: the lock step's remote lines, run as written on a copy of the sparse base.
cp -r "$T/w/base" "$T/sp-lock"
nf=$(awk '/^          # NO LAZY FETCH from here on/ { f = 1 } f && /^          git -C "\$W\/base" (remote|config)|^          \[ -z|^            \|\| \{ echo "FAULT: the base still has a remote/ { print substr($0, 11) } f && /nothing was judged"; exit 1; }$/ { exit }' "$WF")
[ "$(printf '%s\n' "$nf" | grep -c .)" = 4 ] && ok "the lock step carries the four no-lazy-fetch lines" || bad "the lock step's no-lazy-fetch lines: [$nf]"
BEFORE_NF=$(git -C "$T/sp-lock" config --get remote.origin.promisor || true)
got=$( ( set -eu; W="$T/x"; mkdir -p "$W"; ln -s "$T/sp-lock" "$W/base"; eval "$nf"; echo PASSED ) 2>&1 | tail -n 1)
[ -n "$BEFORE_NF" ] && [ "$got" = PASSED ] && ok "AFTER: on the blobless base (remote.origin.promisor was '$BEFORE_NF') the lines leave no remote and no promisor" || bad "the no-lazy-fetch lines on the fixture: [$got] (promisor before: [$BEFORE_NF])"
git -C "$T/sp-lock" diff --quiet HEAD -- lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain && ok "the checker's config diff still runs on it (no blob of a checked-out file is missing)" || bad "the checker's config diff fails on the base without a remote"
git -C "$T/sp-lock" cat-file -p "HEAD:lean/PEqualNP/Outside/L_c.lean" >/dev/null 2>&1 && bad "a blob not checked out was read (fetched?) after the remote was removed" || ok "a blob not checked out cannot be fetched any more: a git call needing it fails loudly"

# (e) og-validate-oncall's read: past the limit, today's tree, never a FAULT; and names that are not on the tree do not count.
cp -r "$T/w/base" "$T/sp-big"; RB=lean/PEqualNP/Outside/R_big_3.lean
out=$(node "$BV" materialise "$T/sp-big" stem "$RB" 2>&1); rc=$?
[ $rc -eq 0 ] && printf '%s' "$out" | grep -q 'checked out whole' && ok "a stem of 260 files on the base: the whole outside folder is checked out, no FAULT ($out)" || bad "a stem past the limit: rc $rc, $out"
out=$(node "$GUARD" number "$RB" "$T/sp-big" "$T/open.json" 7 2>&1); out2=$(node "$GUARD" number "$RB" "$T/full" "$T/open.json" 7 2>&1)
case "$out" in REFUSED*) [ "$out" = "$out2" ] && ok "  and the guard's number check answers as on the full tree ($(printf '%s' "$out" | head -n 1 | cut -c1-80))" || bad "  big stem: sparse [$out] full [$out2]" ;; *) bad "  big stem: the number check passed: $out" ;; esac
cp -r "$T/w/base" "$T/sp-ghost"; printf '["PEqualNP.Outside.L_e"]' > "$T/imports3.json"; mkdir -p "$T/gin" "$T/gfin"
out=$(node "$BV" materialise "$T/sp-ghost" listed "$T/imports3.json" 2>&1); rc=$?
[ $rc -eq 0 ] && [ "$out" = "outside files checked out from the commit for the guard: 2" ] && ok "a file naming 300 modules not on the base: no FAULT, only L_e and L_b checked out ($out)" || bad "ghost names: rc $rc, $out"
a=$(node "$GUARD" closure "$T/sp-ghost" "$T/imports3.json" lean/PEqualNP/Outside/L_z.lean "$T/gin" check 2>&1 | tail -n 1)
b=$(node "$GUARD" closure "$T/full" "$T/imports3.json" lean/PEqualNP/Outside/L_z.lean "$T/gfin" check 2>&1 | tail -n 1)
[ "$a" = "$b" ] && cmp -s "$T/gin/outside-imports.txt" "$T/gfin/outside-imports.txt" && ok "  and the guard's closure answers as on the full tree ($a)" || bad "  ghost names: sparse [$a] full [$b]"
# the restore is judged only by ROOT-OWNED references made before it (og-validate-oncall's read of v2)
vstep=$(step_text "$WF" 'Verify the prepared base, or set it aside for today'"'"'s cold steps')
kstep=$(step_text "$WF" "The prepared base's key, and the folder as it is before the restore")
for l in 'sudo install -d -o root -g root -m 0755 "$ref"' 'sudo install -o root -g root -m 0555 "$(readlink -f "$(command -v node)")" "$ref/node"' \
         'sudo install -o root -g root -m 0444 "$W/base/.github/scripts/base-verify.mjs" "$ref/base-verify.mjs"' \
         'sudo install -o root -g root -m 0444 "$RUNNER_TEMP/w-before.tmp" "$ref/w-before.list"; rm -f "$RUNNER_TEMP/w-before.tmp"' \
         'sudo install -o root -g root -m 0444 "$RUNNER_TEMP/ref.tmp" "$ref/ref.sha256"; rm -f "$RUNNER_TEMP/ref.tmp"'; do
  printf '%s\n' "$kstep" | grep -qxF "          $l" || { bad "the key step lacks: $l"; continue; }
done
printf '%s\n' "$kstep" | grep -q 'ref=/opt/pnp-ref' && ok "before the restore: node, base-verify.mjs, the W snapshot and their digests are made root-owned in /opt/pnp-ref (outside W)" || bad "the references are not in /opt/pnp-ref"
printf '%s\n' "$vstep" | grep -q 'sha256sum -c --quiet --strict ref.sha256' && printf '%s\n' "$vstep" | grep -q 'cmp -s "$ref/w-before.list"' \
  && ! printf '%s\n' "$vstep" | grep -qE 'node "\$W/|RUNNER_TEMP/bv|RUNNER_TEMP/w-before' && [ "$(printf '%s\n' "$vstep" | grep -c '"$ref/node" "$ref/base-verify.mjs"')" = 2 ] \
  && ok "after the restore: the references' digests are checked, and only the root-owned copy snapshots and verifies" || bad "the verify step uses a reference the restore account could write"
# the workflow's own probe lines, run as written: they pass on a folder root owns and FAULT on one this account owns
probe=$(printf '%s\n' "$kstep" | awk '/# THE PROBE:/ { f = 1; next } f && /\[ "\$\(stat -c/ { exit } f { print substr($0, 11) }')
[ "$(printf '%s\n' "$probe" | grep -c .)" = 4 ] && ok "the probe is four lines (each reference, then a new file)" || bad "the probe lines: [$probe]"
RO=/usr/bin; [ "$(id -u)" != 0 ] && [ "$(stat -f %u "$RO" 2>/dev/null || stat -c %u "$RO")" = 0 ] || RO=
if [ -n "$RO" ]; then
  got=$( ( set -eu; ref=$RO; eval "$probe"; echo PASSED ) 2>&1 | tail -n 1)
  [ "$got" = PASSED ] && ok "the probe passes on a root-owned folder ($RO): this account cannot write there" || bad "the probe on $RO: [$got]"
fi
mkdir -p "$T/mine"; : > "$T/mine/node"
got=$( ( set -eu; ref="$T/mine"; eval "$probe"; echo PASSED ) 2>&1 | tail -n 1)
case "$got" in FAULT*) ok "the probe FAULTs on a folder this account owns ($(printf '%s' "$got" | cut -c1-60))" ;; *) bad "the probe passed on a folder this account owns: [$got]" ;; esac
# an ordinary extraction, as this account, aimed into a root-owned folder, writes nothing there
if [ -n "$RO" ]; then
  mkdir -p "$T/tarsrc/usr/bin"; printf 'x\n' > "$T/tarsrc/usr/bin/pnp-probe-$$"
  ( cd "$T/tarsrc" && tar -cf "$T/p.tar" usr/bin/pnp-probe-$$ )
  ( cd / && tar -xf "$T/p.tar" ) >/dev/null 2>&1; rc=$?
  [ $rc -ne 0 ] && [ ! -e "/usr/bin/pnp-probe-$$" ] && ok "an extraction as this account into a root-owned folder fails and leaves nothing (tar exit $rc)" || bad "the extraction wrote into $RO"
fi

# (f) THE HOST'S 5xx (30 Nov 13:0xZ: 23 runs ended FAULT at step 4 on a host 500, curl exit 22): every curl of the
#     judging workflow, in both jobs, retries as the desk-row fetch already did (--retry 3 --retry-all-errors).
n_all=$(grep -cE '^ *(get\(\) \{ )?curl ' "$WF"); n_retry=$(grep -E '^ *(get\(\) \{ )?curl ' "$WF" | grep -c -- '--retry 3 --retry-all-errors')
[ "$n_all" -ge 5 ] && [ "$n_all" = "$n_retry" ] && ok "every curl of authoritative.yml retries a host error ($n_retry of $n_all)" || bad "curl calls without a retry: $((n_all - n_retry)) of $n_all"
for j in check read; do job_text "$WF" "$j" | grep -q "get() { curl -sSf --proto '=https' --max-redirs 0 --max-filesize 20000000 --retry 3 --retry-all-errors" \
  && ok "the $j job's get() retries" || bad "the $j job's get() does not retry"; done

# (g) THE INSTALLER'S 0777 FOLDER (first prepare-base run, 13:43Z): the manifest refuses it; prepare-base normalises the
#     modes first, exactly as the check job's lock step does to the same tree, and then the manifest passes.
mstep=$(step_text "$PB" 'Write the manifest and check it')
printf '%s\n' "$mstep" | grep -qxF '          chmod -R a+rX,go-w "$W/elan" "$W/base/lean/.lake"' \
  && [ "$(printf '%s\n' "$mstep" | grep -nxF '          chmod -R a+rX,go-w "$W/elan" "$W/base/lean/.lake"' | cut -d: -f1)" -lt "$(printf '%s\n' "$mstep" | grep -n 'base-verify.mjs" manifest' | cut -d: -f1)" ] \
  && ok "prepare-base normalises modes (a+rX,go-w) before it writes the manifest" || bad "prepare-base writes the manifest without normalising the installer's modes"
grep -qF 'chmod -R a+rX,go-w "$W"' "$WF" && ok "  the same modes the check job's lock step gives its whole tree" || bad "  the check job's lock step chmod is not a+rX,go-w"
chmod 777 "$R1"; out=$(node "$BV" manifest "$KEY" "$T/m777" "$R1" "$R2" 2>&1); rc=$?
[ $rc -ne 0 ] && printf '%s' "$out" | grep -q 'writable by group or others (0777)' && ok "BEFORE: a 0777 toolchain folder is refused by the manifest, as on the runner" || bad "a 0777 folder was not refused: $out"
chmod -R a+rX,go-w "$R1" "$R2"; out=$(node "$BV" manifest "$KEY" "$T/m777" "$R1" "$R2" 2>&1); rc=$?
[ $rc -eq 0 ] && ok "AFTER: the same folders pass once the line has run ($out)" || bad "after the normalising line the manifest still refuses: $out"

echo "prepared-base: $pass passed, $failed failed"
times
[ $failed -eq 0 ]
