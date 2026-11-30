#!/bin/bash
# tests/head-entry.test.sh: the judging workflow's ONE ENTRY OF THE HEAD, run as written.
#
# The lines between "# HEAD ENTRY BEGIN" and "# HEAD ENTRY END" are cut out of BOTH jobs of
# .github/workflows/authoritative.yml (the test first requires the two cuts to be the same text) and run here
# unchanged, followed by the guard's pr mode, on LOCAL fixture repositories built with git mktree and
# git commit-tree. No network: the workflow's https://github.com/ address is sent to a file:// folder by
# url.<base>.insteadOf in a private git config, and the fixture serves with uploadpack.allowFilter, so the
# trees-only fetch is a real filtered fetch.
#
# FAIL BEFORE / PASS AFTER: one fixture of more than 80,000 entries whose recursive tree, in the API's JSON
# shape, is over 20,000,000 bytes: the old read's --max-filesize 20000000 refuses it (shown with curl on the
# JSON), while the new lines and the guard pass on the same commit.
#
#   bash tests/head-entry.test.sh        (from the repository root; prints one line per case and a total)
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
WF="$ROOT/.github/workflows/authoritative.yml"
GUARD="$ROOT/.github/scripts/outside-guard.mjs"
T="$ROOT/tests/.head-entry-work"
rm -rf "$T"; mkdir -p "$T"
trap 'rm -rf "$T"' EXIT
pass=0; failed=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { failed=$((failed + 1)); echo "FAIL $1"; }

# ---- the workflow's own text --------------------------------------------------------------------------------
cut_block() {  # $1 = the job's fail() echo prefix; prints that job's block, ten spaces of indent removed
  awk -v pfx="$1" '
    index($0, "fail() { echo \"" pfx) { job = 1 }
    job && /# HEAD ENTRY BEGIN/ { on = 1 }
    on { print substr($0, 11) }
    on && /# HEAD ENTRY END/ { exit }' "$WF"
}
cut_block 'FAULT: ' > "$T/check.block"
cut_block 'READ-JOB: ' > "$T/read.block"
grep -q 'HEAD ENTRY END' "$T/check.block" && grep -q 'git -C "$W/head" --literal-pathspecs ls-tree' "$T/check.block" \
  && ok "the block is found in the check job ($(wc -l < "$T/check.block" | tr -d ' ') lines)" || bad "the block is not found in the check job"
cmp -s "$T/check.block" "$T/read.block" && ok "the check job and the read job run the same text" || bad "the two jobs' blocks differ"
# The two jobs' fail() lines, as written.
FAIL_CHECK=$(grep -m1 -E '^ +fail\(\) \{ echo "FAULT: ' "$WF" | sed 's/^ *//')
FAIL_READ=$(grep -m1 -E '^ +fail\(\) \{ echo "READ-JOB: ' "$WF" | sed 's/^ *//')
[ -n "$FAIL_CHECK" ] && [ -n "$FAIL_READ" ] && ok "both jobs define fail()" || bad "a job has no fail()"
# The old read, for the fail-before half: the API tree read and the get() cap of the original step.
grep -q 'max-filesize 20000000' "$WF" && ok "the jobs' API reads keep the 20,000,000-byte cap" || bad "no 20,000,000-byte cap found"
grep -q 'git/trees/\$head?recursive=1' "$WF" && bad "a recursive tree read is still in the workflow" || ok "no recursive tree read is left in the workflow"

# ---- a private git configuration: no system or user config, the host's address sent to the fixture -------
export GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 HOME="$T/home"
export GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=fixture@example.invalid GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=fixture@example.invalid
export GIT_AUTHOR_DATE='2026-11-30T00:00:00Z' GIT_COMMITTER_DATE='2026-11-30T00:00:00Z'
mkdir -p "$HOME" "$T/srv/o"
gitconf() { printf '[url "file://%s/srv/"]\n\tinsteadOf = https://github.com/\n[protocol]\n\tversion = 2\n' "$T" > "$1"; }
gitconf "$T/gitconfig"; export GIT_CONFIG_GLOBAL="$T/gitconfig"
SRV="$T/srv/o/r.git"
git init -q --bare "$SRV"; git -C "$SRV" config uploadpack.allowFilter true
G() { git -C "$SRV" "$@"; }

F=lean/PEqualNP/Outside/L_meta_632.lean
CONTENT=$(printf 'import Mathlib\ntheorem PEqualNP.Outside.L_meta_632 : True := trivial\n' | G hash-object -w --stdin)
OTHER=$(printf 'import Mathlib\n-- another file\n' | G hash-object -w --stdin)
EMPTY=$(G hash-object -w --stdin < /dev/null)
SUBC=$(G commit-tree "$(printf '' | G mktree)" -m sub)            # a commit for a nested repository entry
# tree_with "<mode> <type> <sha>" : a commit whose tree holds README plus that entry at $F (or no entry when "")
tree_with() {
  local leaf readme outside peq lean root
  readme=$(printf 'readme\n' | G hash-object -w --stdin)
  if [ -n "$1" ]; then
    set -- $1
    leaf=$(printf '%s %s %s\tL_meta_632.lean\n100644 blob %s\tL_other.lean\n' "$1" "$2" "$3" "$OTHER" | G mktree)
  else
    leaf=$(printf '100644 blob %s\tL_other.lean\n' "$OTHER" | G mktree)
  fi
  peq=$(printf '040000 tree %s\tOutside\n' "$leaf" | G mktree)
  lean=$(printf '040000 tree %s\tPEqualNP\n' "$peq" | G mktree)
  root=$(printf '100644 blob %s\tREADME.md\n040000 tree %s\tlean\n' "$readme" "$lean" | G mktree)
  G commit-tree "$root" -m case
}
DIRT=$(printf '100644 blob %s\tinner.lean\n' "$CONTENT" | G mktree)

# One case: build pr.json and files.json, run the block (as the check job would, with its fail()), then the guard.
# $1 name, $2 head, $3 files.json sha, $4 expected: OK, or a REFUSED/FAULT pattern; optional $5 = a hook run between
# the block and the guard (the malformed-listing case only).
run_case() {
  local name=$1 head=$2 fsha=$3 want=$4 hook=${5:-} d out rc last
  d="$T/case-$pass-$failed"; rm -rf "$d"; mkdir -p "$d/api" "$d/in"
  printf '{"state":"open","base":{"repo":{"full_name":"o/r"},"ref":"main"},"head":{"sha":"%s"},"user":{"login":"someone"},"changed_files":1}\n' "$head" > "$d/api/pr.json"
  printf '[{"filename":"%s","status":"added","sha":"%s"}]\n' "${FNAME:-$F}" "$fsha" > "$d/api/files.json"
  out=$( (
    set -eu
    W=$d GITHUB_REPOSITORY=${REPO:-o/r}
    eval "$FAIL_CHECK"
    source "$T/check.block"
    if [ -n "$hook" ]; then "$hook" "$W/api/entry.lstree"; fi
    [ ! -e "$W/head" ] || { echo "LEFT: the head folder was not removed"; exit 1; }
    r=$(node "$GUARD" pr "$W/api/pr.json" "$W/api/files.json" "$W/api/entry.lstree" "$GITHUB_REPOSITORY" main "$W/in") || { printf '%s\n' "$r"; exit 1; }
    printf '%s\n' "$r"
    [ "$(printf '%s\n' "$r" | tail -n 1)" = "GUARD OK: pr" ] || { echo "FAULT: the guard did not say GUARD OK: pr"; exit 1; }
    echo "PASSED size=$(cat "$W/in/pr.size") blob=$(cat "$W/in/pr.blob")"
  ) 2>"$d/stderr" ); rc=$?
  last=$(printf '%s\n' "$out" | tail -n 1)
  if [ "$want" = OK ]; then
    [ $rc -eq 0 ] && case "$last" in PASSED*) true ;; *) false ;; esac && ok "$name: $last" || bad "$name: rc=$rc out=[$out] err=[$(tr '\n' ' ' < "$d/stderr")]"
  else
    [ $rc -ne 0 ] && printf '%s\n' "$out" | grep -Eq "$want" && ! printf '%s\n' "$out" | grep -q 'GUARD OK' \
      && ok "$name: $(printf '%s\n' "$out" | grep -E "$want" | head -n 1)" || bad "$name: rc=$rc out=[$out] err=[$(tr '\n' ' ' < "$d/stderr")]"
  fi
}

H_PLAIN=$(tree_with "100644 blob $CONTENT")
run_case "a plain file passes" "$H_PLAIN" "$CONTENT" OK
run_case "absent" "$(tree_with "")" "$CONTENT" '^REFUSED: the file is not in the tree of the head commit$'
run_case "a symbolic link" "$(tree_with "120000 blob $CONTENT")" "$CONTENT" '^REFUSED: the file must be a plain file'
run_case "an executable" "$(tree_with "100755 blob $CONTENT")" "$CONTENT" '^REFUSED: the file must be a plain file'
run_case "a nested repository (160000)" "$(tree_with "160000 commit $SUBC")" "$CONTENT" '^REFUSED: the file must be a plain file'
run_case "a directory at the path" "$(tree_with "040000 tree $DIRT")" "$CONTENT" '^REFUSED: the file must be a plain file'
run_case "a different object id" "$H_PLAIN" "$OTHER" '^REFUSED: the file list and the tree disagree about the content$'
run_case "an empty file" "$(tree_with "100644 blob $EMPTY")" "$EMPTY" '^REFUSED: the file must be between 1 and 524288 bytes$'
spoil() { printf '100644 blob %s\t%s\0' "$CONTENT" "$F" > "$1"; }   # no size: the shape of ls-tree without -l
REPO=o/missing run_case "a failed fetch: unreachable remote" "$H_PLAIN" "$CONTENT" '^FAULT: the head commit could not be fetched; nothing was judged$'
run_case "a failed fetch: unknown head" 0123456789abcdef0123456789abcdef01234567 "$CONTENT" '^FAULT: the head commit could not be fetched; nothing was judged$'
# a name that is not of the outside folder's shape never reaches git: the listing stays empty, the guard refuses on the name
FNAME='lean/PEqualNP/Outside/../../../README.md' run_case "a climbing name never reaches git" "$H_PLAIN" "$CONTENT" '^REFUSED: the one file must be'
# The lazy fetch of the one blob (ls-tree -l needs its size) fails: the remote answers the trees and then dies.
cat > "$T/once-upload-pack" <<EOF
#!/bin/sh
n=\$(cat "$T/upload-count" 2>/dev/null || echo 0); n=\$((n + 1)); echo \$n > "$T/upload-count"
[ \$n -le 1 ] || { echo "fixture: the remote is gone" >&2; exit 1; }
exec git upload-pack "\$@"
EOF
chmod +x "$T/once-upload-pack"; rm -f "$T/upload-count"
gitconf "$T/gitconfig-once"; printf '[remote "origin"]\n\tuploadpack = %s\n' "$T/once-upload-pack" >> "$T/gitconfig-once"
GIT_CONFIG_GLOBAL="$T/gitconfig-once" run_case "a failed fetch of the one blob (the listing's size)" "$H_PLAIN" "$CONTENT" '^FAULT: the head commit could not be listed; nothing was judged$'
[ "$(cat "$T/upload-count" 2>/dev/null)" = 2 ] && ok "  (that remote was asked twice: the trees, then the one blob)" || bad "  the once-remote was asked $(cat "$T/upload-count" 2>/dev/null) times"
run_case "a malformed listing (written after the block, before the guard)" "$H_PLAIN" "$CONTENT" '^REFUSED: the listing of the head commit is not in the form git ls-tree -l -z gives' spoil

# ---- what the fetch brings, read point (1): the block's own fetch and listing lines, without its last rm -----
I="$T/inspect"; mkdir -p "$I/api"
printf '[{"filename":"%s","status":"added","sha":"%s"}]\n' "$F" "$CONTENT" > "$I/api/files.json"
grep -v '^  rm -rf "\$W/head"$' "$T/check.block" > "$I/block-without-rm"
[ "$(diff "$T/check.block" "$I/block-without-rm" | grep -c '^<')" = 1 ] || bad "read point (1): the inspection copy differs by more than the rm line"
( set -eu; W=$I GITHUB_REPOSITORY=o/r head=$H_PLAIN; eval "$FAIL_CHECK"; source "$I/block-without-rm" ) >"$I/stdout" 2>"$I/stderr"
if [ -d "$I/head/.git" ]; then
  files=$(find "$I/head" -mindepth 1 -maxdepth 1 ! -name .git | wc -l | tr -d ' ')
  shallow=$(git -C "$I/head" rev-parse --is-shallow-repository)
  promisor=$(git -C "$I/head" config remote.origin.promisor)
  has_one=$(GIT_NO_LAZY_FETCH=1 git -C "$I/head" cat-file -e "$CONTENT" 2>/dev/null && echo yes || echo no)
  has_other=$(GIT_NO_LAZY_FETCH=1 git -C "$I/head" cat-file -e "$OTHER" 2>/dev/null && echo yes || echo no)
  refs=$(git -C "$I/head" for-each-ref | wc -l | tr -d ' ')
  [ "$files" = 0 ] && [ "$shallow" = true ] && [ "$promisor" = true ] && [ "$has_one" = yes ] && [ "$has_other" = no ] && [ "$refs" = 0 ] \
    && ok "read point (1): nothing checked out ($files files), shallow, promisor, the one blob only (listed blob $has_one, its sibling $has_other), $refs refs" \
    || bad "read point (1): files=$files shallow=$shallow promisor=$promisor one=$has_one other=$has_other refs=$refs"
else bad "read point (1): no head folder to inspect: $(cat "$I/stdout" "$I/stderr" | tr '\n' ' ')"; fi

# ---- FAIL BEFORE / PASS AFTER: a tree too large for the old read -------------------------------------------
N=79995
PAD=pad_entry_with_a_long_name_as_in_a_large_tree
big_leaf=$(awk -v n=$N -v b="$EMPTY" -v pad="$PAD" 'BEGIN { for (i = 0; i < n; i++) printf "100644 blob %s\t%s_%06d.lean\n", b, pad, i }' | G mktree)
bulk=$(printf '040000 tree %s\tbulk\n' "$big_leaf" | G mktree)
leaf=$(printf '100644 blob %s\tL_meta_632.lean\n040000 tree %s\tarchive\n' "$CONTENT" "$bulk" | G mktree)
peq=$(printf '040000 tree %s\tOutside\n' "$leaf" | G mktree)
lean=$(printf '040000 tree %s\tPEqualNP\n' "$peq" | G mktree)
H_BIG=$(G commit-tree "$(printf '040000 tree %s\tlean\n' "$lean" | G mktree)" -m big)
# The recursive tree in the host's JSON shape: {sha, url, tree:[{path,mode,type,sha,size,url}], truncated}, its url
# strings of the host's form and length for this repository's name.
API_REPO=https://api.github.com/repos/open-goat/pequalnp-proofs
# (sizes: every bulk entry is the empty blob; the one other blob's size is read once, so no per-entry size lookups)
G ls-tree -r -t --full-tree "$H_BIG" | awk -v api="$API_REPO" -v top="$(G rev-parse "$H_BIG^{tree}")" -v empty="$EMPTY" \
  -v csha="$CONTENT" -v csize="$(G cat-file -s "$CONTENT")" -v count="$T/big-count" '
  BEGIN { printf "{\"sha\":\"%s\",\"url\":\"%s/git/trees/%s\",\"tree\":[", top, api, top }
  { split($0, tab, "\t"); split(tab[1], f, " +"); sep = (NR > 1 ? "," : "")
    if (f[2] == "blob") printf "%s{\"path\":\"%s\",\"mode\":\"%s\",\"type\":\"blob\",\"sha\":\"%s\",\"size\":%d,\"url\":\"%s/git/blobs/%s\"}", sep, tab[2], f[1], f[3], (f[3] == csha ? csize : (f[3] == empty ? 0 : -1)), api, f[3]
    else printf "%s{\"path\":\"%s\",\"mode\":\"%s\",\"type\":\"tree\",\"sha\":\"%s\",\"url\":\"%s/git/trees/%s\"}", sep, tab[2], f[1], f[3], api, f[3] }
  END { printf "],\"truncated\":false}"; print NR > count }' > "$T/big-tree.json"
entries=$(cat "$T/big-count")
grep -q '"size":-1' "$T/big-tree.json" && bad "the large fixture's JSON has an entry of unknown size"
bytes=$(wc -c < "$T/big-tree.json" | tr -d ' ')
[ "$entries" -ge 80000 ] && [ "$bytes" -gt 20000000 ] && ok "the large fixture: $entries entries, its API tree $bytes bytes" || bad "the large fixture is too small: $entries entries, $bytes bytes"
# BEFORE: the old get()'s cap on that answer (curl --max-filesize 20000000; the file:// scheme stands for the API).
curl -sSf --max-filesize 20000000 -o "$T/old-tree.json" "file://$T/big-tree.json" 2>"$T/old.err"; crc=$?
[ $crc -eq 63 ] && ok "BEFORE: the old read's 20,000,000-byte cap refuses it (curl exit $crc: $(tr -d '\n' < "$T/old.err"))" || bad "BEFORE: the old cap did not refuse (curl exit $crc)"
# AFTER: the new lines and the guard on the same commit.
run_case "AFTER: the new lines pass on the same commit" "$H_BIG" "$CONTENT" OK

echo "head-entry: $pass passed, $failed failed"
times
[ $failed -eq 0 ]
