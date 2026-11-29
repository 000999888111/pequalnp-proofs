#!/usr/bin/env python3
"""Count decisions in a trusted, receipt-only export on stdin. No path arguments.

Legacy shape categories give an upper bound. Exact deltas need the differential
decision in a bound rd-2 receipt. A changed independent decision is an error.
"""
import hashlib
import json
import re
import runpy
import sys
from collections import Counter
from pathlib import Path

VOCAB = runpy.run_path(str(Path(__file__).with_name('read-decision.py')))
STRUCTURAL = VOCAB['STRUCTURAL']
FIELDS = ('decision', 'classes', 'nshapes', 'shapes')
CANDIDATE = ['COL0', 'ident', 'sym']
HEX = re.compile('[0-9a-f]{64}')


# Fixed team paths only. Receipt fields never choose a file to open.
PRODUCERS = ('.github/workflows/authoritative.yml', '.github/scripts/outside-guard.mjs',
             'tools/outside-read.py', 'tools/read-decision.py', 'tools/read-parse.sh',
             'tools/read-sandbox.sh', 'tools/read-receipt.sh')
ROOT = Path(__file__).resolve().parent.parent


def rd2_pins():
    pins = {}
    for path in (*PRODUCERS, 'tools/read-col0.py'):
        data = (ROOT / path).read_bytes()
        pins[path] = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    return pins


def require(ok):
    if not ok:
        raise ValueError


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs))
    return obj


def checked_state(obj, version):
    state = {k: obj[k] for k in FIELDS}
    decision, classes, count, rows = (state[k] for k in FIELDS)
    require(isinstance(classes, list) and classes == sorted(set(classes)))
    require(set(classes) <= set(VOCAB['VERSIONS'][version]))
    require(type(count) is int and 0 <= count <= VOCAB['MAX_COUNT'])
    require(isinstance(rows, list) and len(rows) == min(count, VOCAB['MAX_SHAPES']))
    for line, code, first, prev in rows:
        require(type(line) is int and 0 <= line <= VOCAB['MAX_COUNT'])
        require(all(c in VOCAB['CODES'] for c in code.split('+')))
        require(first in VOCAB['TOKENS'] and prev in VOCAB['TOKENS'])
    require((decision == 'HOLD' and count and not classes)
            or (decision == 'UNION' and classes and not count)
            or (decision == 'PLAIN' and not classes and not count))
    return state


def read_projection(rc, pins):
    version = rc['classifier']
    require(rc['v'] == 2 and rc['job'] == 'read' and rc['authorized'] == list(VOCAB['VERSIONS'][version]))
    if version == 'rd-2':
        require(rc['producer'] == pins)
    else:
        require(set(rc['producer']) == set(PRODUCERS))
        require(all(re.fullmatch('[0-9a-f]{40}', value) for value in rc['producer'].values()))
    run, attempt, sha = rc['run_id'], rc['run_attempt'], rc['sha256']
    require(all(type(i) is int and i > 0 for i in (rc['pr'], run, attempt)) and HEX.fullmatch(sha))
    check = rc['check']
    require(check['verdict'] == 'ACCEPTED' and check['file_sha256'] == sha)
    require(all(check[k] == rc[k] for k in ('pr', 'blob', 'head')) and check['file'] == rc['path'])
    match = re.fullmatch(r'lean/PEqualNP/Outside/([A-Za-z0-9_]{1,200})\.lean', rc['path'])
    require(match)
    # Only an identity is retained. The path is never used as a filesystem name.
    check_id = hashlib.sha256(json.dumps(check, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    identity = (rc['pr'], rc['base'], sha, check_id)
    key = (rc['repo'], run, attempt)
    trial = checked_state(rc, version)
    if version == 'rd-1':
        return key, identity, version, (trial, None, None)
    if 'baseline' not in rc:
        # A failed parser or invalid decision has no trustworthy baseline.
        require(trial == VOCAB['ERROR'] and 'binding' not in rc and 'operand_shapes' not in rc)
        return key, identity, version, (None, trial, None)
    name_hash = hashlib.sha256(('PEqualNP.Outside.' + match[1]).encode()).hexdigest()
    require(rc['binding'] == [str(run), str(attempt), sha, name_hash])
    if isinstance(rc['baseline'], str):
        canonical = json.dumps(trial, sort_keys=True, separators=(',', ':')).encode()
        require(rc['baseline'] == hashlib.sha256(canonical).hexdigest())
        baseline = checked_state(trial, 'rd-1')
    else:
        baseline = checked_state(rc['baseline'], 'rd-1')
    count = rc['operand_shapes']
    visible = sum(row[0] > 0 and row[1:] == CANDIDATE for row in baseline['shapes'])
    hidden = baseline['nshapes'] - len(baseline['shapes'])
    require(type(count) is int and visible <= count <= visible + hidden)
    return key, identity, version, (baseline, trial, count)


def audit(receipts):
    attempts = {}
    pins = rd2_pins()
    for line in receipts:
        require(len(line) <= 8192 + len(b'READ-RECEIPT \n') and line.startswith(b'READ-RECEIPT '))
        rc = json.loads(line[len(b'READ-RECEIPT '):], object_pairs_hook=unique)
        key, identity, version, projection = read_projection(rc, pins)
        seen_id, versions = attempts.setdefault(key, (identity, {}))
        require(identity == seen_id and versions.setdefault(version, projection) == projection)

    cleared = unchanged = unresolved = missing = held = 0
    reasons, categories = Counter(), Counter()
    for _, versions in attempts.values():
        old = versions.get('rd-1')
        new = versions.get('rd-2')
        baseline, trial, count = new or old
        if old and baseline:
            require(old[0] == baseline)
        if baseline is None:
            # An error in a trial cannot establish equivalence to a baseline.
            # If the standalone baseline exists, any different outcome is a drift.
            if old:
                require(old[0] == trial)
                baseline = old[0]
            else:
                missing += 1
                continue
        if baseline['decision'] == 'HOLD':
            held += 1
        for _, code, first, prev in baseline['shapes']:
            reasons.update(code.split('+'))
            categories[(first, prev)] += 1

        if trial is None:
            if baseline['decision'] == 'HOLD' and all(row[0] > 0 and row[1:] == CANDIDATE for row in baseline['shapes']):
                unresolved += 1
            else:
                unchanged += 1
        elif trial == baseline:
            unchanged += 1
        else:
            require(baseline['decision'] == 'HOLD' and count == baseline['nshapes'])
            require(trial['decision'] == 'UNION' and STRUCTURAL in trial['classes'])
            cleared += 1
    upper = cleared + unresolved + missing
    return dict(files=len(attempts), baseline_held=held, verified_clearances=cleared,
                exact_clearances=cleared if upper == cleared else None, clearance_upper_bound=upper,
                unchanged=unchanged, unresolved=unresolved, missing_baseline=missing,
                comparison_complete=(unresolved == missing == 0), checker_verdict_mismatches=0, visible_reason_counts=dict(reasons),
                visible_shape_counts=[[a, b, n] for (a, b), n in sorted(categories.items())])


if __name__ == '__main__':
    try:
        require(len(sys.argv) == 1)
        print(json.dumps(audit(sys.stdin.buffer), separators=(',', ':'), sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError):
        sys.exit('Shadow audit failed on a receipt, producer pin, binding, checker record, or decision difference.')
