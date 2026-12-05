#!/bin/bash
# THE PARSE, as the read job runs it (27 Nov; round two 14:33Z). One home for the workflow and the Linux diagnostic:
#   read-parse.sh <classifier tools dir> <proof.lean> <judge blob> <out dir> [--rd-2 run attempt stem]
# Builds a fresh jail in <out dir>/jail with a read-only copy of the selected classifier files and the one file, runs
# tools/read-sandbox.sh (from the same tools dir) under sudo with an empty environment, and writes <out>/decision.json
# (the sandbox's standard output; its errors are dropped) and <out>/status. The status is taken by an explicit
# conditional, so a failing sandbox is recorded as its nonzero status and never stops this script before the write;
# tools/read-receipt.sh turns any status but 0 into the fixed HOLD with ERROR. This script itself always exits 0.
# (CERT-ROUTE CAP) The size the check job admitted comes from READ_MAX_BYTES (set by the read job): only 524288 or
# 16777216 is taken, anything else (or nothing) is 524288. It goes into the jail as in/maxbytes, read only, beside the file.
set -u
t=$1; f=$2; judge=$3; out=$4; J="$out/jail"
shift 4
case "${READ_MAX_BYTES:-}" in 16777216) maxbytes=16777216 ;; *) maxbytes=524288 ;; esac
sources=("$t/read-decision.py" "$t/outside-read.py")
if [ "${1:-}" = --rd-2 ]; then sources+=("$t/read-col0.py"); fi
mkdir -p "$out"; : > "$out/decision.json"; echo none > "$out/status"
if { [ ! -e "$J" ] || chmod -R u+w "$J"; } && rm -rf "$J" && mkdir -p "$J/tools" "$J/in" \
   && cp "${sources[@]}" "$J/tools/" && cp "$f" "$J/in/proof.lean" && echo "$maxbytes" > "$J/in/maxbytes" \
   && chmod 0444 "$J"/tools/*.py "$J/in/proof.lean" "$J/in/maxbytes" && chmod 0555 "$J/tools" "$J/in" "$J"; then
  if sudo -n /usr/bin/env -i PATH=/usr/bin:/bin /bin/sh "$t/read-sandbox.sh" "$J" "$judge" "$@" > "$out/decision.json" 2>/dev/null; then rc=0; else rc=$?; fi
else rc=jail; fi
echo "$rc" > "$out/status"
echo "parse exit $rc"
exit 0
