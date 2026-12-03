"""tools/credit-record.py: the checker's original-run record, form v6 (scratch-credrec/CREDIT-RECORD-FORM-v6.md).

  python3 -I tools/credit-record.py <repo> <pr> <run id> <attempt> <job id> <output folder>

<repo> must be exactly open-goat/pequalnp-proofs; any other is refused before any call.

Reads the run attempt itself (gh api repos/<repo>/actions/runs/<run>/attempts/<attempt>) and refuses unless it is a
workflow_dispatch run of .github/workflows/authoritative.yml on the default branch whose head commit is on the default
branch's own history (compare/<default>...<run head> answers behind or identical); reads authoritative.yml AT that head
by named path (contents/...?ref=<run head>) for its git object. Then reads the attempt's job list (gh api repos/<repo>/actions/runs/<run>/attempts/<attempt>/jobs) and the ONE job's log
(gh api repos/<repo>/actions/jobs/<job>/logs). The log is outside text: it is held in memory only, never printed,
logged or written. From it the producer takes only the project's own tagged line(s):
  - a READ job: the single 'READ-RECEIPT <json>' line (tools/read-receipt.sh of the proofs repository);
  - a CHECK job: the single 'OUTSIDE <json>' line and at most one 'head commit: <40hex>   file: <path>   content hash:
    <40hex>' line, both inside the ONE verdict step (the step whose group opens '##[group]Run # SECOND WALL: '); a line
    of either kind anywhere else, or a log without exactly one verdict-step section, refuses.
k is bound ONLY from the payload's own path (a CHECK record's payload 'file', a READ receipt's 'path'; V_<gap>__k<k>.lean),
never from the head commit: line; a value unit whose payload carries no path has k null and listed in missing.
log_sha256 is the SHA-256 of the whole log as served. The three times (v6): run_started_at and run_updated_at from the run
attempt, check_completed_at from the original check job in the attempt's job list (no extra call).
It writes ONE read-only record (canonical JSON, sorted keys, UTF-8, trailing newline), never over an existing file, and
prints ONE line: '<file name> <sha256>' (exit 0) or 'REFUSED: <why>' (exit 2). Standard library only.
"""
import base64, datetime, hashlib, json, os, re, subprocess, sys

FORM = 6  # the wire version equals the form version (form v6)
REPO = 'open-goat/pequalnp-proofs'  # the one repository a record is made for
# What log_sha256 is the digest of: the raw bytes of the jobs/<id>/logs endpoint, as served (not 'gh run view --log' form).
LOG_REPRESENTATION = 'jobs-endpoint-raw'
WORKFLOW_PATH = '.github/workflows/authoritative.yml'
# For a run created after this time, the workflow object must be one of the intake's RD_PRODUCERS workflow objects.
# The full ids of the intake's RD_PRODUCERS workflow objects, as read by the checker seat, plus stage-2 v4's; anything else after the cutoff is refused.
RD_CUTOFF = '2026-11-30T10:24:00Z'
RD_WORKFLOW_BLOBS = frozenset({
    '540cbb0477c989538c6bacce0ce2ef9c49c70b0c',
    '45d8ad449ee9af2c870b0c8074b46740e5bb8d1c',
    '2b6b72bfd836115c2eccb341e30a5cb91225a7c0',
    'dea628801e7da9846ba65b94626eaa6603ed52b6',
    'efd357bda9f09760e5dc0f3e60a2c85f1dd27920',
    'ceef48b058087ed09062fa84d26bd57320e37b0c',   # stage-2 PREPARED-BASE v4 (ogchecker-2, 30 Nov 13:21Z): the host-500 retry
})
V_FILE_RE = re.compile(r'^lean/PEqualNP/Outside/V_[a-z0-9_]+__k(0|[1-9][0-9]{0,3})\.lean$')
# Row 5 (folder sharding, 30 Nov): a new value file may also sit at Outside/<kind>/b<id // 1000>/<name>; the kind
# folder must be the file's own kind and the bucket must be its id // 1000 (checked in k_of). The flat path stays valid.
V_SHARD_RE = re.compile(r'^lean/PEqualNP/Outside/V_([a-z]+)/b(0|[1-9][0-9]*)/V_\1_([1-9][0-9]*)__k(0|[1-9][0-9]{0,3})\.lean$')
NUM_RE = re.compile(r'[1-9][0-9]{0,19}')
H40 = re.compile(r'[0-9a-f]{40}')
H64 = re.compile(r'[0-9a-f]{64}')
# GitHub's job-log line prefix: an ISO time with fractional seconds, then one space (the first line may carry a BOM).
STAMP = re.compile(rb'^(?:\xef\xbb\xbf)?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z ')
STEP = re.compile(rb'^##\[group\]Run ')          # every step's log section opens with this line
VERDICT_STEP = b'##[group]Run # SECOND WALL: '    # the verdict step's own opening (its script's first line)
POST = b'Post job cleanup.'
HEAD_TAG = b'head commit:'
HEAD_LINE = re.compile(rb'head commit: ([0-9a-f]{40})   file: (\S+)   content hash: ([0-9a-f]{40})')


class Refuse(Exception):
    pass


def gh_fetch(path):
    """One gh api call; its bytes stay in memory. Nothing of its output or error is ever printed."""
    try:
        p = subprocess.run(['gh', 'api', path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        raise Refuse('could not run gh for ' + path.rsplit('/', 1)[-1])
    if p.returncode != 0:
        what = 'log' if path.endswith('/logs') else 'job list' if path.endswith('/jobs') else 'run identity'
        raise Refuse('gh could not fetch the ' + what)
    return p.stdout


def canon(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'))


def git_blob(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def body_lines(log):
    """The log's lines without GitHub's time prefix and line-end CR. Indexed, so sections can be told apart."""
    out = []
    for raw in log.split(b'\n'):
        if raw.endswith(b'\r'):
            raw = raw[:-1]
        out.append(STAMP.sub(b'', raw, count=1))
    return out


def verdict_section(lines):
    """(start, end) line indices of the ONE verdict step section: from its own '##[group]Run # SECOND WALL: ' line to the
    next step's '##[group]Run ' line (or 'Post job cleanup.', or the log's end). Not exactly one: refuse."""
    starts = [i for i, ln in enumerate(lines) if ln.startswith(VERDICT_STEP)]
    if len(starts) != 1:
        raise Refuse('%s verdict-step sections in the log, not one' % ('no' if not starts else len(starts)))
    s = starts[0]
    e = s + 1
    while e < len(lines) and not (STEP.match(lines[e]) or lines[e].startswith(POST)):
        e += 1
    return s, e


def tagged(lines, tag):
    """(index, exact payload bytes) of every line that starts with '<tag> '."""
    pre = tag + b' '
    return [(i, ln[len(pre):]) for i, ln in enumerate(lines) if ln.startswith(pre)]


def parse_payload(raw):
    try:
        obj = json.loads(raw.decode('utf-8'))
    except (UnicodeDecodeError, ValueError):
        raise Refuse('the payload is not JSON')
    if not isinstance(obj, dict):
        raise Refuse('the payload is not a JSON object')
    return obj


def jobs_of(listing, run, attempt):
    try:
        jobs = json.loads(listing.decode('utf-8'))['jobs']
        assert isinstance(jobs, list)
        out = []
        for j in jobs:
            out.append({k: j.get(k) for k in ('id', 'name', 'run_id', 'run_attempt', 'status', 'conclusion',
                                              'started_at', 'completed_at')})
    except Exception:
        raise Refuse('the job list is not in the API form')
    for j in out:
        if j['run_id'] != run or j['run_attempt'] != attempt:
            raise Refuse('the job list names a job of another run or attempt')
    return out


def when(s):
    try:
        return datetime.datetime.strptime(s, '%Y-%m-%dT%H:%M:%SZ')
    except (TypeError, ValueError):
        raise Refuse('a job time is not in the API form')


def stamp(s):
    """A host time kept as served: None when absent, else it must be in the API form."""
    if s is None:
        return None
    when(s)
    return s


def api_json(raw, what):
    try:
        obj = json.loads(raw.decode('utf-8'))
        assert isinstance(obj, dict)
    except Exception:
        raise Refuse('the ' + what + ' is not in the API form')
    return obj


def run_identity(repo, run, attempt, fetch, gated_blob=None):
    """The run's own identity, read from the host; refuses anything but a project-dispatched authoritative.yml run whose
    head is on the default branch's history. Returns (workflow_path, event, run_head_sha, workflow_blob, run_started_at, run_updated_at)."""
    r = api_json(fetch('repos/%s/actions/runs/%d/attempts/%d' % (repo, run, attempt)), 'run')
    if r.get('id') != run or r.get('run_attempt') != attempt:
        raise Refuse("the host's run is not that run and attempt")
    wpath, event, head_sha, branch = r.get('path'), r.get('event'), r.get('head_sha'), r.get('head_branch')
    if wpath != WORKFLOW_PATH:
        raise Refuse('the run is not of ' + WORKFLOW_PATH)
    if event != 'workflow_dispatch':
        raise Refuse("the run's event is not workflow_dispatch")
    if not (isinstance(head_sha, str) and H40.fullmatch(head_sha)):
        raise Refuse("the run's head commit is not 40 hex")
    rrepo = r.get('repository') if isinstance(r.get('repository'), dict) else {}
    if rrepo.get('full_name') not in (None, repo):
        raise Refuse('the run belongs to another repository')
    default = rrepo.get('default_branch')
    if default is None:
        default = api_json(fetch('repos/%s' % repo), 'repository').get('default_branch')
    if not (isinstance(default, str) and default):
        raise Refuse('the default branch could not be read')
    if branch != default:
        raise Refuse("the run's head branch is not the default branch")
    # base = the default branch, head = the run's commit: 'behind' or 'identical' means the run's commit is on its history.
    # (This corrects the leg brief's compare/<run head>...<default>, which answers 'ahead' for a good run; seat ruling 30 Nov.)
    c = api_json(fetch('repos/%s/compare/%s...%s' % (repo, default, head_sha)), 'compare')
    if c.get('status') not in ('behind', 'identical') or c.get('ahead_by') != 0:
        raise Refuse("the run's head commit is not on the default branch's history")
    w = api_json(fetch('repos/%s/contents/%s?ref=%s' % (repo, WORKFLOW_PATH, head_sha)), 'workflow file')
    blob = w.get('sha')
    if w.get('path') != WORKFLOW_PATH or w.get('type') != 'file' or not (isinstance(blob, str) and H40.fullmatch(blob)):
        raise Refuse("the workflow file at the run's head is not one file")
    if w.get('encoding') == 'base64' and isinstance(w.get('content'), str):
        try:
            body = base64.b64decode(w['content'])
        except ValueError:
            raise Refuse("the workflow file's content is not base64")
        if git_blob(body) != blob:
            raise Refuse("the workflow file's content does not hash to its object")
    created = when(r.get('created_at'))
    # gated_blob (the hosted re-emit pilot only): the ONE object a calling gate authenticated for THIS run; it admits
    # nothing but the object read at this run's own head, and None keeps the rule above unchanged.
    if created > when(RD_CUTOFF) and blob not in RD_WORKFLOW_BLOBS and blob != gated_blob:
        raise Refuse('a run after ' + RD_CUTOFF + ' on a workflow object not in RD_PRODUCERS')
    return wpath, event, head_sha, blob, stamp(r.get('run_started_at')), stamp(r.get('updated_at'))


def k_of(ukind, payload_path, record_path):
    """k ONLY from the payload's own path, never from a head commit: line. A value unit is kind 'value', or a V_ file by
    the payload's path or the record's path. For a value unit: no payload path gives (None, True), k then missing; a
    payload path that does not match V_FILE_RE refuses. Returns (k, is_value)."""
    def is_v(x):
        return isinstance(x, str) and x.rsplit('/', 1)[-1].startswith('V_')
    if ukind == 'value' or is_v(payload_path) or is_v(record_path):
        if payload_path is None:
            return None, True
        m = V_FILE_RE.fullmatch(payload_path) if isinstance(payload_path, str) else None
        if m:
            return int(m.group(1)), True
        m = V_SHARD_RE.fullmatch(payload_path) if isinstance(payload_path, str) else None
        if not m or int(m.group(2)) != int(m.group(3)) // 1000:
            raise Refuse('a value unit whose payload path does not match V_FILE_RE')
        return int(m.group(4)), True
    return None, False


def produce(repo, pr, run, attempt, job, outdir, fetch=gh_fetch, producer=None, now=None, gated_blob=None):
    """Returns (file name, sha256). Raises Refuse with the one reason."""
    if repo != REPO:
        raise Refuse('the repository is not ' + REPO)
    for name, v in (('pr', pr), ('run', run), ('attempt', attempt), ('job', job)):
        if not NUM_RE.fullmatch(v):
            raise Refuse('the ' + name + ' is not a number')
    pr, run, attempt, job = int(pr), int(run), int(attempt), int(job)
    if gated_blob is not None and not (isinstance(gated_blob, str) and H40.fullmatch(gated_blob)):
        raise Refuse('the gated workflow object is not 40 hex')

    workflow_path, event, run_head_sha, workflow_blob, run_started_at, run_updated_at = run_identity(repo, run, attempt,
                                                                                                    fetch, gated_blob)

    jobs = jobs_of(fetch('repos/%s/actions/runs/%d/attempts/%d/jobs' % (repo, run, attempt)), run, attempt)
    mine = [j for j in jobs if j['id'] == job]
    if len(mine) != 1:
        raise Refuse('the job id does not belong to that run and attempt')
    me = mine[0]
    checks = [j for j in jobs if j['name'] == 'check']
    reads = [j for j in jobs if j['name'] == 'read']
    if me['name'] == 'read':
        kind = 'READ-RECEIPT'
        if len(checks) != 1 or len(reads) != 1 or len(jobs) != 2:
            raise Refuse('the attempt is not exactly one check job and one read job')
        c, r = checks[0], reads[0]
        if c['conclusion'] != 'success' or r['conclusion'] != 'success':
            raise Refuse('the check job or the read job of the attempt did not succeed')
        if when(r['started_at']) < when(c['completed_at']):
            raise Refuse('the read job started before the check job completed')
        check_job_id, read_job_id = c['id'], r['id']
        check_completed_at = stamp(c['completed_at'])  # the original CHECK job's, never the read job's
    elif me['name'] == 'check':
        kind = 'CHECK-RECORD'
        if len(checks) != 1:
            raise Refuse('the attempt has not exactly one check job')
        if me['conclusion'] != 'success':
            raise Refuse('the check job did not succeed')
        if len(reads) > 1:
            raise Refuse('the attempt has more than one read job')
        check_job_id, read_job_id = me['id'], (reads[0]['id'] if reads else None)
        check_completed_at = stamp(me['completed_at'])
    else:
        raise Refuse('the job is neither the check job nor the read job')

    log = fetch('repos/%s/actions/jobs/%d/logs' % (repo, job))
    log_sha = hashlib.sha256(log).hexdigest()
    lines = body_lines(log)
    del log
    missing = set()
    rec = {'v': FORM, 'repo': repo, 'pr': pr, 'run_id': run, 'run_attempt': attempt, 'job_id': job,
           'job_name': me['name'], 'line_kind': kind}

    if kind == 'READ-RECEIPT':
        found = tagged(lines, b'READ-RECEIPT')
        if len(found) != 1:
            raise Refuse('%s READ-RECEIPT lines, not one' % ('no' if not found else len(found)))
        raw = found[0][1]
        payload_sha = hashlib.sha256(raw).hexdigest()
        p = parse_payload(raw)
        chk = p.get('check') if isinstance(p.get('check'), dict) else {}
        for fact, got, want in (('repo', p.get('repo'), repo), ('pr', p.get('pr'), pr), ('run_id', p.get('run_id'), run),
                                ('run_attempt', p.get('run_attempt'), attempt), ('job', p.get('job'), 'read'),
                                ('check.pr', chk.get('pr'), pr)):
            if got != want:
                raise Refuse('the receipt disagrees with the original identity on ' + fact)
        if p.get('sha256') is not None and 'file_sha256' in chk:
            # present beside a top-level sha256 but null or not 64 hex: refuse; the comparison is never skipped
            if not (isinstance(chk['file_sha256'], str) and H64.fullmatch(chk['file_sha256'])):
                raise Refuse("the receipt's check record's file_sha256 is present but not 64 hex")
            if chk['file_sha256'] != p.get('sha256'):
                raise Refuse("the receipt's sha256 and its check record's file_sha256 disagree")
        for fact, top, sub in (('head', 'head', 'head'), ('path', 'path', 'file'), ('blob', 'blob', 'blob')):
            if chk.get(sub) is not None and chk.get(sub) != p.get(top):
                raise Refuse('the receipt and its check record disagree on ' + fact)
        head, path, blob = p.get('head'), p.get('path'), p.get('blob')
        head_source = 'payload' if head is not None else None
        payload_path = p.get('path')  # k from the receipt's own path only
        fsha = chk.get('file_sha256', p.get('sha256'))
        ssha = chk.get('statement_sha256')
        gap, ukind, verdict = chk.get('gap'), chk.get('kind'), chk.get('verdict')
        reader = {f: p.get(f) for f in ('classifier', 'decision', 'classes', 'authorized')}
        for f, v in reader.items():
            if v is None:
                missing.add('reader.' + f)
    else:
        vs, ve = verdict_section(lines)
        found = tagged(lines, b'OUTSIDE')
        if any(not (vs < i < ve) for i, _ in found):
            raise Refuse('an OUTSIDE line outside the verdict step')
        if len(found) != 1:
            raise Refuse('%s OUTSIDE lines, not one' % ('no' if not found else len(found)))
        at, raw = found[0]
        payload_sha = hashlib.sha256(raw).hexdigest()
        p = parse_payload(raw)
        if p.get('pr') != pr:
            raise Refuse('the check record disagrees with the original identity on pr')
        heads = [i for i, ln in enumerate(lines) if ln.startswith(HEAD_TAG)]
        if any(not (vs < i < ve) for i in heads):
            raise Refuse('a head commit: line outside the verdict section')
        if len(heads) > 1:
            raise Refuse('more than one head commit: line in the verdict section')
        line = None
        if heads:
            m = HEAD_LINE.fullmatch(lines[heads[0]])
            if not m:
                raise Refuse('the head commit: line is not of the form head commit: <40 hex>   file: <path>   content hash: <40 hex>')
            line = {'head': m.group(1).decode(), 'path': m.group(2).decode('utf-8', 'replace'), 'blob': m.group(3).decode()}
        pay = {'head': p.get('head'), 'path': p.get('path', p.get('file')), 'blob': p.get('blob')}
        got, from_line = {}, False
        for fact in ('head', 'path', 'blob'):
            if pay[fact] is not None and line is not None and pay[fact] != line[fact]:
                raise Refuse('hold: the payload and the head commit: line disagree on ' + fact)
            if pay[fact] is not None:
                got[fact] = pay[fact]
            elif line is not None:
                got[fact], from_line = line[fact], True
            else:
                got[fact] = None
        head, path, blob = got['head'], got['path'], got['blob']
        head_source = None if head is None and path is None and blob is None else ('head-line' if from_line else 'payload')
        fsha, ssha = p.get('file_sha256'), p.get('statement_sha256')
        gap, ukind, verdict = p.get('gap', p.get('lemma')), p.get('kind'), p.get('verdict')
        reader = None
        missing.add('reader')
        payload_path = p.get('file')  # k from the payload's own file, NEVER from the head commit: line
    del lines
    k, is_value = k_of(ukind, payload_path, path)
    if is_value and k is None:
        missing.add('k')

    for fact, v in (('head', head), ('blob', blob)):
        if v is not None and not (isinstance(v, str) and H40.fullmatch(v)):
            raise Refuse('the ' + fact + ' is not 40 hex')
    for fact, v in (('file_sha256', fsha), ('statement_sha256', ssha)):
        if v is not None and not (isinstance(v, str) and H64.fullmatch(v)):
            raise Refuse('the ' + fact + ' is not 64 hex')
    for fact, v in (('head', head), ('path', path), ('blob', blob), ('file_sha256', fsha), ('statement_sha256', ssha),
                    ('gap', gap), ('kind', ukind), ('verdict', verdict), ('run_started_at', run_started_at),
                    ('check_completed_at', check_completed_at), ('run_updated_at', run_updated_at)):
        if v is None:
            missing.add(fact)

    if producer is None:
        with open(os.path.abspath(__file__), 'rb') as fh:
            producer = git_blob(fh.read())
    rec.update({'workflow_path': workflow_path, 'event': event, 'run_head_sha': run_head_sha,
                'workflow_blob': workflow_blob, 'log_sha256': log_sha, 'log_representation': LOG_REPRESENTATION,
                'payload_sha256': payload_sha, 'payload': json.loads(canon(p)), 'head': head, 'path': path,
                'blob': blob, 'head_source': head_source, 'file_sha256': fsha, 'statement_sha256': ssha, 'gap': gap,
                'kind': ukind, 'k': k, 'verdict': verdict, 'reader': reader,
                # added AFTER payload_sha256, from the original attempt's job list, never from the receipt
                'check_job_id': check_job_id, 'read_job_id': read_job_id,
                # v6: the three times, from the run attempt and the original check job (JSON already fetched)
                'run_started_at': run_started_at, 'check_completed_at': check_completed_at,
                'run_updated_at': run_updated_at,
                'missing': sorted(missing), 'producer': producer,
                'produced_at': now or datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')})
    data = (canon(rec) + '\n').encode('utf-8')
    name = 'CREDIT-REC.%s.%d.%d.%d.%d.json' % (repo.replace('/', '_'), pr, run, attempt, job)
    dest = os.path.join(outdir, name)
    try:
        fd = os.open(dest, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o444)
    except FileExistsError:
        raise Refuse('a record of that name already exists; a record is never rewritten')
    except OSError:
        raise Refuse('the output folder cannot be written')
    with os.fdopen(fd, 'wb') as fh:
        fh.write(data)
    return name, hashlib.sha256(data).hexdigest()


def main(argv):
    if len(argv) != 7:
        print('REFUSED: usage: credit-record.py <repo> <pr> <run id> <attempt> <job id> <output folder>')
        return 2
    try:
        name, sha = produce(*argv[1:])
    except Refuse as e:
        print('REFUSED: ' + str(e))
        return 2
    print(name + ' ' + sha)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
