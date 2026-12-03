"""tools/reemit/v6form.py: the roster row form and the v6 record form, shared by the hosted re-emit (reemit.py) and the
verifier the drain runs on the downloaded artifact (verify-artifact.py). Standard library only, no host call.

THE ROSTER ROW (reemit/roster.jsonl, one canonical JSON object per line, keys exactly ROW_KEYS; founder seat ruling,
hub 6b1189d996: the roster carries only what the Mac holds):
  pr, run      positive integers (the frozen PR and its authoritative run)
  unit         the unit's gap id, L-<kind>-<id>
  kind, path   "surplus" with path the unit's L_ file (an ordinary second), or "check" with path the exact value file
               V_..__k<k>.lean; k is DERIVED from the path (row_k), null for surplus
  head         the accepted head, 40 hex
The attempt, the check and read job ids and the reader decision are DERIVED on the runner (reemit.py derive) and handed
to record_problems as `derived`, with the workflow object the gate authenticated at the run's head (`workflow`).

THE RECORD FORM is the hub's (hub/lib/pnp/credit_record.js RECORD_FORM, PAYLOAD_FORM and readerCleared, as cut in
owe-by-digest: kind "surplus" with k null for an ordinary second), applied against the roster row, plus three things the
hub does not ask and this re-emit does: the record carries exactly the producer's field set (RECORD_KEYS), its head is the
roster's head, and its payload is the strict read-receipt v2 shape (payload_problem), every string of it an id, a digest,
a path of the fixed forms or a reader vocabulary word, so nothing free-form can ride a record.
"""
import datetime, hashlib, json, re

FORM_V = 6
REPO = 'open-goat/pequalnp-proofs'
WORKFLOW = '.github/workflows/authoritative.yml'
GRANTED_LINE_KINDS = ('READ-RECEIPT',)
READERS = ('PLAIN', 'UNION')
H40 = re.compile(r'[0-9a-f]{40}')
H64 = re.compile(r'[0-9a-f]{64}')
ISO_RE = re.compile(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d{1,3})?Z')
NAME_RE = re.compile(r'CREDIT-REC\.(.+)\.([1-9]\d*)\.([1-9]\d*)\.([1-9]\d*)\.([1-9]\d*)\.json')
GAP_RE = re.compile(r'L-[a-z0-9]+(-[a-z0-9]+)*')
# The authoritative guard's own forms (.github/scripts/outside-guard.mjs L_FILE_RE; tools/reemit/credit-record.py V_*).
L_FILE_RE = re.compile(r'lean/PEqualNP/Outside/L_[a-z0-9_]+\.lean')
V_FILE_RE = re.compile(r'lean/PEqualNP/Outside/V_[a-z0-9_]+__k(0|[1-9][0-9]{0,3})\.lean')
V_SHARD_RE = re.compile(r'lean/PEqualNP/Outside/V_([a-z]+)/b(0|[1-9][0-9]*)/V_\1_([1-9][0-9]*)__k(0|[1-9][0-9]{0,3})\.lean')
ANY_FILE_RE = re.compile(r'lean/PEqualNP/Outside/[A-Za-z0-9_]{1,200}\.lean')  # tools/read-receipt.sh's path form
WORD_RE = re.compile(r'[a-z][a-z0-9-]{0,63}')                   # a reader class name
CLASSIFIER_RE = re.compile(r'rd-[0-9]{1,3}')
TOKEN_RE = re.compile(r'[a-z][a-z0-9_]{0,31}(:[a-z_]{1,32})?')  # a reader vocabulary token (empty, ident, kw:theorem)
CODE_RE = re.compile(r'[A-Z][A-Z0-9]{0,15}(\+[A-Z][A-Z0-9]{0,15}){0,7}')
PRODUCER_KEY_RE = re.compile(r'(\.github/(workflows|scripts)|tools)/[a-z0-9_.-]{1,64}')

ROW_KEYS = ('head', 'kind', 'path', 'pr', 'run', 'unit')
RECORD_KEYS = frozenset((
    'v', 'repo', 'pr', 'run_id', 'run_attempt', 'job_id', 'job_name', 'line_kind', 'workflow_path', 'event',
    'run_head_sha', 'workflow_blob', 'log_sha256', 'log_representation', 'payload_sha256', 'payload', 'head', 'path',
    'blob', 'head_source', 'file_sha256', 'statement_sha256', 'gap', 'kind', 'k', 'verdict', 'reader', 'check_job_id',
    'read_job_id', 'run_started_at', 'check_completed_at', 'run_updated_at', 'missing', 'producer', 'produced_at'))
PAYLOAD_KEYS = frozenset(('authorized', 'base', 'blob', 'check', 'classes', 'classifier', 'decision', 'head', 'job',
                          'nshapes', 'path', 'pr', 'producer', 'repo', 'run_attempt', 'run_id', 'sha256', 'shapes', 'v'))
PAYLOAD_RD2_KEYS = frozenset(('baseline', 'binding', 'operand_shapes'))
CHECK_KEYS = frozenset(('blob', 'children', 'children_sha256', 'file', 'file_sha256', 'gap', 'head', 'kind',
                        'last_sha256', 'manifest_sha256', 'pr', 'statement_sha256', 'verdict'))


def canon(obj):
    """The producer's canonical JSON (tools/reemit/credit-record.py canon): sorted keys, no spaces, UTF-8."""
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'))


def is_int(x, lo=0):
    return isinstance(x, int) and not isinstance(x, bool) and x >= lo


def is_str(x, rx):
    return isinstance(x, str) and rx.fullmatch(x) is not None


def iso(x):
    if not is_str(x, ISO_RE):
        return False
    try:
        datetime.datetime.strptime(x[:19], '%Y-%m-%dT%H:%M:%S')
    except ValueError:
        return False
    return True


def when(x):
    return datetime.datetime.strptime(x[:19], '%Y-%m-%dT%H:%M:%S').timestamp() + (float('0' + x[19:-1]) if x[19:-1] else 0)


def value_k(path):
    """The k of a value file path (flat or sharded, the bucket checked), else None."""
    if not isinstance(path, str):
        return None
    m = V_FILE_RE.fullmatch(path)
    if m:
        return int(m.group(1))
    m = V_SHARD_RE.fullmatch(path)
    if m and int(m.group(2)) == int(m.group(3)) // 1000:
        return int(m.group(4))
    return None


def row_problem(row):
    """The roster row against its form: the first field that is off, or None."""
    if not isinstance(row, dict) or tuple(sorted(row)) != ROW_KEYS:
        return 'keys'
    for f in ('pr', 'run'):
        if not is_int(row[f], 1):
            return f
    if not (is_str(row['unit'], GAP_RE) and len(row['unit']) <= 64):
        return 'unit'
    if not is_str(row['head'], H40):
        return 'head'
    if row['kind'] == 'surplus':
        if not is_str(row['path'], L_FILE_RE):
            return 'path'
    elif row['kind'] == 'check':
        if value_k(row['path']) is None:
            return 'path'
    else:
        return 'kind'
    return None


def row_k(row):
    """k of a well-formed row: null for an ordinary second (surplus), the value file's own k otherwise."""
    return None if row['kind'] == 'surplus' else value_k(row['path'])


def payload_problem(p):
    """The read receipt (v2) in its strict shape: the first field that is off, or None. The shape is what
    tools/read-receipt.sh prints for a PLAIN or UNION decision; every string is a fixed form."""
    if not isinstance(p, dict):
        return 'payload'
    keys = set(p)
    if keys != PAYLOAD_KEYS and keys != PAYLOAD_KEYS | PAYLOAD_RD2_KEYS:
        return 'payload.keys'
    if p['v'] != 2 or p['job'] != 'read' or p['repo'] != REPO:
        return 'payload.v'
    for f in ('pr', 'run_id', 'run_attempt'):
        if not is_int(p[f], 1):
            return 'payload.' + f
    for f in ('head', 'blob', 'base'):
        if not is_str(p[f], H40):
            return 'payload.' + f
    if not is_str(p['sha256'], H64):
        return 'payload.sha256'
    if not is_str(p['path'], ANY_FILE_RE):
        return 'payload.path'
    if not is_str(p['classifier'], CLASSIFIER_RE):
        return 'payload.classifier'
    for f in ('authorized', 'classes'):
        if not (isinstance(p[f], list) and len(p[f]) <= 16 and all(is_str(x, WORD_RE) for x in p[f])):
            return 'payload.' + f
    if p['decision'] not in READERS or p['shapes'] != [] or not is_int(p['nshapes'], 0):
        return 'payload.decision'
    pr = p['producer']
    if not (isinstance(pr, dict) and 1 <= len(pr) <= 16 and all(is_str(a, PRODUCER_KEY_RE) and is_str(b, H40)
                                                                for a, b in pr.items())):
        return 'payload.producer'
    c = p['check']
    if not (isinstance(c, dict) and set(c) == CHECK_KEYS):
        return 'payload.check'
    if not (is_int(c['pr'], 1) and is_int(c['children'], 0) and is_str(c['gap'], GAP_RE)
            and c['kind'] in ('check', 'refute', 'reduce', 'surplus') and is_str(c['file'], ANY_FILE_RE)
            and is_str(c['head'], H40) and is_str(c['blob'], H40) and c['verdict'] == 'ACCEPTED'
            and all(is_str(c[f], H64) for f in ('children_sha256', 'file_sha256', 'last_sha256', 'manifest_sha256',
                                                 'statement_sha256'))):
        return 'payload.check'
    if 'baseline' in p:
        b = p['baseline']
        if not (is_str(b, H64) or baseline_ok(b)):
            return 'payload.baseline'
        if not (isinstance(p['binding'], list) and len(p['binding']) == 4
                and all(isinstance(x, str) and re.fullmatch(r'[0-9a-f]{64}|[1-9][0-9]{0,19}', x) for x in p['binding'])):
            return 'payload.binding'
        if not is_int(p['operand_shapes'], 0):
            return 'payload.operand_shapes'
    return None


def baseline_ok(b):
    """An rd-2 baseline object: the earlier rd-1 decision, whose shapes are [count, code, token, token]."""
    return (isinstance(b, dict) and set(b) == {'classes', 'decision', 'nshapes', 'shapes'}
            and b['decision'] in ('PLAIN', 'UNION', 'HOLD') and is_int(b['nshapes'], 0)
            and isinstance(b['classes'], list) and all(is_str(x, WORD_RE) for x in b['classes'])
            and isinstance(b['shapes'], list) and len(b['shapes']) <= 32
            and all(isinstance(s, list) and len(s) == 4 and is_int(s[0], 0) and is_str(s[1], CODE_RE)
                    and is_str(s[2], TOKEN_RE) and is_str(s[3], TOKEN_RE) for s in b['shapes']))


def reader_cleared(rd):
    """credit_record.js readerCleared: PLAIN with no classes, or UNION whose every class is authorized."""
    if not (isinstance(rd, dict) and isinstance(rd.get('classifier'), str) and isinstance(rd.get('decision'), str)
            and isinstance(rd.get('classes'), list) and isinstance(rd.get('authorized'), list)):
        return False
    if rd['decision'] == 'PLAIN':
        return rd['classes'] == []
    if rd['decision'] == 'UNION':
        return len(rd['classes']) > 0 and all(x in rd['authorized'] for x in rd['classes'])
    return False


def record_problems(r, row, derived, name, producer):
    """The record against the hub's v6 form, the roster row and what the runner derived (`derived`: attempt, check_job,
    read_job). Returns the failing field names (empty: it passes). `name` is the record's file name (its key),
    `producer` the pinned producer object. The reader decision is the receipt's own: it must be cleared."""
    if not isinstance(r, dict):
        return ['record']
    if set(r) != RECORD_KEYS:
        return ['keys']
    surplus = row['kind'] == 'surplus'
    m = NAME_RE.fullmatch(name or '')
    key_job = (m.group(5) if m and m.group(1) == REPO.replace('/', '_') and m.group(2) == str(row['pr'])
               and m.group(3) == str(row['run']) and m.group(4) == str(derived['attempt']) else None)
    rd = r['reader']
    form = (
        ('v', r['v'] == FORM_V and not isinstance(r['v'], bool)),
        ('repo', r['repo'] == REPO),
        ('pr', is_int(r['pr']) and r['pr'] == row['pr']),
        ('run_id', is_int(r['run_id']) and r['run_id'] == row['run']),
        ('run_attempt', is_int(r['run_attempt']) and r['run_attempt'] == derived['attempt']),
        ('job_id', is_int(r['job_id']) and str(r['job_id']) == key_job and r['job_id'] == derived['read_job']),
        ('job_name', r['job_name'] == 'read'),
        ('line_kind', r['line_kind'] in GRANTED_LINE_KINDS),
        ('payload_sha256', is_str(r['payload_sha256'], H64)),
        ('log_sha256', is_str(r['log_sha256'], H64)),
        ('log_representation', r['log_representation'] == 'jobs-endpoint-raw'),
        ('payload', isinstance(r['payload'], dict)),
        ('head', is_str(r['head'], H40) and r['head'] == row['head']),
        ('path', r['path'] == row['path']),
        ('blob', is_str(r['blob'], H40)),
        ('head_source', r['head_source'] == 'payload'),
        ('file_sha256', is_str(r['file_sha256'], H64)),
        ('statement_sha256', is_str(r['statement_sha256'], H64)),
        ('gap', r['gap'] == row['unit']),
        ('kind', r['kind'] == ('surplus' if surplus else 'check')),
        ('k', r['k'] is None if surplus else (is_int(r['k']) and r['k'] == row_k(row))),
        ('workflow_path', r['workflow_path'] == WORKFLOW),
        ('event', r['event'] == 'workflow_dispatch'),
        ('run_head_sha', is_str(r['run_head_sha'], H40)),
        ('workflow_blob', is_str(r['workflow_blob'], H40) and r['workflow_blob'] == derived['workflow']),
        ('verdict', r['verdict'] == 'ACCEPTED'),
        ('reader', reader_cleared(rd) and rd.get('decision') in READERS),
        ('check_job_id', is_int(r['check_job_id']) and r['check_job_id'] == derived['check_job']),
        ('read_job_id', is_int(r['read_job_id']) and r['read_job_id'] == r['job_id']),
        ('run_started_at', iso(r['run_started_at'])),
        ('check_completed_at', iso(r['check_completed_at']) and iso(r['run_started_at'])
         and when(r['check_completed_at']) >= when(r['run_started_at'])),
        ('run_updated_at', iso(r['run_updated_at'])),
        ('missing', r['missing'] == []),
        ('producer', r['producer'] == producer),
        ('produced_at', iso(r['produced_at'])),
    )
    bad = [f for f, ok in form if not ok]
    p = r['payload'] if isinstance(r['payload'], dict) else {}
    shape = payload_problem(p)
    if shape:
        return bad + [shape]
    rd = rd if isinstance(rd, dict) else {}
    agree = (  # credit_record.js PAYLOAD_FORM: each present and equal to what the record states
        ('payload.pr', p['pr'], r['pr']), ('payload.run_id', p['run_id'], r['run_id']),
        ('payload.run_attempt', p['run_attempt'], r['run_attempt']), ('payload.head', p['head'], r['head']),
        ('payload.blob', p['blob'], r['blob']), ('payload.path', p['path'], r['path']),
        ('payload.sha256', p['sha256'], r['file_sha256']), ('payload.classifier', p['classifier'], rd.get('classifier')),
        ('payload.decision', p['decision'], rd.get('decision')), ('payload.classes', p['classes'], rd.get('classes')),
        ('payload.authorized', p['authorized'], rd.get('authorized')), ('payload.check.pr', p['check']['pr'], r['pr']),
        ('payload.check.gap', p['check']['gap'], r['gap']), ('payload.check.kind', p['check']['kind'], r['kind']),
        ('payload.check.file', p['check']['file'], r['path']), ('payload.check.head', p['check']['head'], r['head']),
        ('payload.check.blob', p['check']['blob'], r['blob']),
        ('payload.check.file_sha256', p['check']['file_sha256'], r['file_sha256']),
        ('payload.check.statement_sha256', p['check']['statement_sha256'], r['statement_sha256']),
        ('payload.check.verdict', p['check']['verdict'], r['verdict']))
    bad += [f for f, a, b in agree if a != b]
    # The receipt line is jq -cS output of these fixed-form fields: its canonical bytes ARE the line the producer hashed.
    if hashlib.sha256(canon(p).encode('utf-8')).hexdigest() != r['payload_sha256']:
        bad.append('payload_sha256')
    return bad
