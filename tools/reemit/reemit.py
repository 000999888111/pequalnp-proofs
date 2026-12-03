"""tools/reemit/reemit.py: THE BOUNDED PILOT. Re-emit the checker's v6 credit records for the founder-approved pilot roster,
INSIDE a hosted run (.github/workflows/reemit-v6.yml, which pins the roster's sha256). Standard library only.

  python3 -I -B -S tools/reemit/reemit.py --roster <roster.jsonl> --roster-sha256 <64 hex> --rows <n> --chunk-size <n>
      --chunk-index <i> --producer <40 hex> --out <empty folder> --stage <empty folder>

THE PRODUCER is tools/reemit/credit-record.py: the landed open-goat/pequalnp tools/credit-record.py (object e433e68f,
its RD_WORKFLOW_BLOBS unchanged) plus ONE narrow parameter, gated_blob: the one workflow object this gate authenticated
for the exact run, honored only when it equals the object the producer itself reads at that run's head. Its git object
is the record's `producer` and must equal --producer. It is driven through the landed batch tool's paced host gate
(tools/reemit/credit-record-batch.py Gate: one call a second, every call counted, host output never printed).
THE ROSTER is refused whole (exit 2, nothing written) unless its sha256 is --roster-sha256, it has exactly --rows rows,
every line is a canonical JSON row of v6form.ROW_KEYS (pr, run, unit, kind, path, head: founder seat ruling hub
6b1189d996), and no pr and no run repeats. The chunk is rows [i*n, i*n+n).
PER ROW, BEFORE THE PRODUCER RUNS, each check a typed code (CODES), the first that fails is the row's one error. The
ONE attempt bound is the run's CURRENT attempt (the run's run_attempt as read now); no earlier attempt is read. Its
authority is checked from API metadata ONLY, and no job log is requested until every one of a, b and c has passed:
  a. THE RUN: authoritative.yml, workflow_dispatch, this repository (run_now); the current attempt on the default
     branch, that run and attempt, completed with success, its head 40 hex (check_attempt).
  b. THE WORKFLOW OBJECT: authoritative.yml at the run's head is one of exactly PILOT_WORKFLOW_OBJECTS
     (WORKFLOW_NOT_PILOT). The approved roster rows do not name it (they are six keys), so the object authenticated
     here is bound per row in the ledger line ('workflow') and must be the record's workflow_blob.
  c. THE RUNNER GROUP: every job of the current attempt ran on the authoritative hosted group: runner group 0 named
     "GitHub Actions", the one label ubuntu-24.04, a runner name "GitHub Actions <n>", no shadow marker (pnp-gcp, group
     6): the hub's eligibility() HOSTED-ONLY-1 gate (hub/lib/pnp/credit_batch.js) narrowed to its group 0 entry.
     Anything else: RUNNER_NOT_AUTHORITATIVE. Then exactly one successful check and one successful read job
     (else NO_SUCCESSFUL_JOBS).
  d. THE HEAD (derive): only now is the current attempt's read-job log fetched, in memory only; it must carry exactly
     one READ-RECEIPT that parses (else RECEIPT_NOT_ONE) and names this pr and this head (else NO_MATCHING_ATTEMPT,
     also when such a receipt exists only at an earlier attempt). Then the run is read again and must still be at the
     same attempt (else RUN_ATTEMPT_MOVED). Any unreadable state refuses; there is never a choice among candidates.
Then the producer runs on the read job with gated_blob (it re-reads nothing: every answer comes from the gate's cache),
its refusal mapped to a code, and the record must pass v6form.record_problems (the hub's v6 form, the roster's head,
kind, k, path, unit and workflow object, the derived attempt and job ids, a cleared reader, the strict receipt shape,
the pinned producer).
A host 403 or 429 stops the chunk: every row after it is HOST_STOPPED. Any other host error is the row's
HOST_ERROR:<step>.<status>: step is the call that failed (run, attempt, repo, contents, jobs, log, blob, rerun, producer) and
status is the three digits of gh's "HTTP <nnn>" line, or "none" when gh printed none (a gh error, a timeout, rc 127).
Only those digits are read from gh's error text; nothing else of it is ever kept, printed or written.
THE LOG is read in two explicit hops (log_two_step), never by a client that follows the redirect: the job-logs endpoint
with the job's token and no redirect following must answer 302, 303 or 307 with a Location that is https on
*.blob.core.windows.net (else HOST_ERROR:log.nolocation or log.badlocation; any other status, log.<status>), and that
signed URL is fetched with NO Authorization header and must answer 200 (else HOST_ERROR:blob.<status>). The token on
the blob hop answers 401 (measured on a run of this workflow's own repository), which is why the hop is explicit.
OUTPUT in --out, and nothing else:
  records/CREDIT-REC.<...>.json            each passing row's record, the producer's exact bytes, read-only
  CREDIT-MANIFEST.<12 hex>.jsonl           the hub's manifest form (credit_record.js manifestRecords), written by the
                                           landed batch tool's write_manifest; packet_sha256 is the roster's sha256
  REEMIT-ROWS.<12 hex roster>.<n>.<i>.jsonl  one header line (naming this hosted run), then one typed line per row:
                                           {i, pr, run, status "ok", attempt, check_job, read_job, workflow, jobs,
                                           name, sha256} (jobs: each job's id, name, labels and runner fields, the
                                           job-group receipt) or {i, pr, run, status "error", code}
The log, the run JSON and the receipt line are held in memory only and never printed, logged or written; a refused
row's record is deleted from the stage. Prints ONE line of counts and codes. Exit 0 when the artifact is written.
"""
import hashlib, importlib.util, json, os, re, stat, sys, urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
MAX_CHUNK = 120
# The four authoritative.yml objects since ceef48b0 (5d381e34, 8beb57a9, d16d88e7, 55be704a): admitted ONLY by this gate,
# per row, for the object read at that run's own head, and only behind the hosted runner-group gate.
PILOT_WORKFLOW_OBJECTS = frozenset({
    '5d381e34e3d605c928d8bf6b5819ca44ff72ad1f',
    '8beb57a984c15a0d739db70e6f089139489ba3e0',
    'd16d88e73f763a7c9717f59c50f36236cd818c10',
    '55be704a4ff4116266e3013a9ddb1eeddb96f837',
})
HOSTED_GROUP = (0, 'GitHub Actions')     # credit_batch.js HOSTED "0|GitHub Actions": label ubuntu-24.04, name "GitHub Actions "
HOSTED_LABEL = 'ubuntu-24.04'
HOSTED_NAME_RE = re.compile(r'GitHub Actions [1-9][0-9]{0,19}')
SHADOW_POOLS, SHADOW_GROUP_IDS = frozenset({'pnp-gcp'}), frozenset({6})
ROWS_FORMAT = 'pnp.reemit-rows/1'


def load(modname, filename):
    spec = importlib.util.spec_from_file_location(modname, os.path.join(HERE, filename))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


form = load('v6form', 'v6form.py')
batch = load('credit_record_batch', 'credit-record-batch.py')

# The producer's refusals, as typed codes (first match). The producer's text is never printed or written.
PRODUCER_CODES = (
    ('the run is not of', 'PRODUCER_RUN_WORKFLOW'),
    ("the run's event", 'PRODUCER_RUN_EVENT'),
    ("the run's head branch", 'PRODUCER_RUN_BRANCH'),
    ("the run's head commit is not on", 'PRODUCER_HEAD_NOT_ON_DEFAULT'),
    ("the run's head commit is not 40", 'PRODUCER_RUN_HEAD_FORM'),
    ('a run after', 'PRODUCER_WORKFLOW_OBJECT'),
    ('the workflow file', 'PRODUCER_WORKFLOW_FILE'),
    ('READ-RECEIPT lines', 'PRODUCER_RECEIPT_COUNT'),
    ('the receipt disagrees', 'PRODUCER_RECEIPT_IDENTITY'),
    ("the receipt's", 'PRODUCER_RECEIPT_CHECK'),
    ('the receipt and its check record', 'PRODUCER_RECEIPT_CHECK'),
    ('the payload is not', 'PRODUCER_RECEIPT_NOT_JSON'),
    ('a value unit whose payload path', 'PRODUCER_VALUE_PATH'),
    ('the attempt is not exactly one check job and one read job', 'PRODUCER_ATTEMPT_JOBS'),
    ('did not succeed', 'PRODUCER_JOBS_NOT_SUCCESS'),
    ('the read job started before', 'PRODUCER_READ_BEFORE_CHECK'),
    ('hex', 'PRODUCER_DIGEST_FORM'),
)
CODES = frozenset(c for _, c in PRODUCER_CODES) | {
    'ROW_FORM', 'RUN_FORM', 'RUN_NOT_THAT_ATTEMPT', 'RUN_NOT_AUTHORITATIVE', 'RUN_NOT_DISPATCH', 'RUN_REPO',
    'RUN_NOT_DEFAULT_BRANCH', 'RUN_NOT_SUCCESS', 'JOBS_FORM', 'JOBS_FOREIGN', 'NO_SUCCESSFUL_JOBS',
    'NO_MATCHING_ATTEMPT', 'RECEIPT_NOT_ONE', 'RUN_ATTEMPT_MOVED', 'WORKFLOW_NOT_PILOT',
    'RUNNER_NOT_AUTHORITATIVE',
    'PRODUCER_OTHER', 'RECORD_NOT_JSON', 'RECORD_DIGEST', 'HOST_ERROR', 'HOST_STOPPED', 'INTERNAL'}
CODE_RE = re.compile(r'[A-Z][A-Z0-9_]*(:[a-z0-9_.]+)?')   # a CODES member, or RECORD:<form field>


class Refused(Exception):
    """The whole chunk is refused before anything is written."""


class RowError(Exception):
    pass


class HostStop(Exception):
    pass


HTTP_STATUS_RE = re.compile(rb'HTTP ([1-5][0-9][0-9])(?![0-9])')
LOG_REDIRECTS = (302, 303, 307)
BLOB_HOST_RE = re.compile(r'[a-z0-9][a-z0-9-]{0,62}\.blob\.core\.windows\.net')
API_ROOT = 'https://api.github.com/'


def http_get(url, auth):
    """One GET with NO redirect following: (status or None, lower-cased headers, body). With auth, the job's own token
    (GH_TOKEN) is sent; without, no Authorization header at all. Nothing of an error is kept but its status."""
    import urllib.error, urllib.request

    class NoFollow(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *a, **kw):
            return None
    headers = {'User-Agent': 'pequalnp-reemit'}
    if auth:
        token = os.environ.get('GH_TOKEN', '')
        if not token:
            return None, {}, b''
        headers.update({'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
                        'X-GitHub-Api-Version': '2022-11-28'})
    try:
        with urllib.request.build_opener(NoFollow).open(urllib.request.Request(url, headers=headers), timeout=120) as r:
            return r.status, {k.lower(): v for k, v in r.headers.items()}, r.read()
    except urllib.error.HTTPError as e:
        hdrs = {k.lower(): v for k, v in (e.headers.items() if e.headers else [])}
        e.close()
        return e.code, hdrs, b''
    except Exception:
        return None, {}, b''


def blob_location(loc):
    """A signed log URL is admitted only as https on *.blob.core.windows.net, default port, no user part."""
    try:
        u = urllib.parse.urlsplit(loc)
        port = u.port
    except (ValueError, TypeError, AttributeError):
        return False
    return (u.scheme == 'https' and isinstance(u.hostname, str) and BLOB_HOST_RE.fullmatch(u.hostname) is not None
            and port in (None, 443) and u.username is None and u.password is None)


def status_word(s):
    return str(s) if isinstance(s, int) and not isinstance(s, bool) and 100 <= s <= 599 else 'none'


def status_of(rc, err):
    """The status class of one failed call: the three digits of gh's first 'HTTP <nnn>', else 'none'."""
    if rc == 0:
        return None
    m = HTTP_STATUS_RE.search(err if isinstance(err, bytes) else b'')
    return m.group(1).decode('ascii') if m else 'none'


class RunGate(batch.Gate):
    """The landed gate, plus a run-long cache of the answers that do not change within a run: the repository, a
    compare of the default branch with a run head, and the workflow file at a commit. It also keeps the status class
    of the last host call (status_of), the only thing ever read from a failed call's error text."""

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.keep = {}
        self.http = http_get                     # (url, auth) -> (status, headers, body); a test injects its fake
        self.step, self.status = None, None
        inner = self.call

        def call(path):
            if path.endswith('/logs'):
                rc, out, err, self.step, self.status = self.log_two_step(path)
                return rc, out, err
            rc, out, err = inner(path)
            self.step, self.status = None, status_of(rc, err)
            return rc, out, err
        self.call = call

    def log_two_step(self, path):
        """(rc, body, synthetic error text, failing step, status) of a job log read in two explicit hops."""
        s, hdrs, body = self.http(API_ROOT + path, True)
        if s == 200:
            return 0, body, b'', None, None
        if s in (403, 429):                      # the landed gate's chunk stop
            return 1, b'', b'HTTP %d' % s, 'log', str(s)
        if s not in LOG_REDIRECTS:
            return 1, b'', b'', 'log', status_word(s)
        loc = hdrs.get('location')
        if not (isinstance(loc, str) and loc):
            return 1, b'', b'', 'log', 'nolocation'
        if not blob_location(loc):
            return 1, b'', b'', 'log', 'badlocation'
        self.calls += 1
        s, _, body = self.http(loc, False)
        if s != 200:
            return 1, b'', b'', 'blob', status_word(s)
        return 0, body, b'', None, None

    def fetch(self, path):
        if path in self.keep:
            return self.keep[path]
        if path == 'repos/' + form.REPO or '/compare/' in path or '/contents/' in path:
            out = self._real(path)
            self.keep[path] = out
            return out
        return super().fetch(path)


def host(gate, step, fn):
    """A gate call at `step`; a 403 or 429 stops the chunk, any other host error is the row's HOST_ERROR:<step>.<status>."""
    try:
        return fn()
    except batch.Stop as e:
        if 'HTTP 403' in str(e) or 'HTTP 429' in str(e):
            raise HostStop()
        raise RowError('HOST_ERROR:%s.%s' % (getattr(gate, 'step', None) or step, getattr(gate, 'status', None) or 'none'))


def load_roster(path, want, nrows):
    try:
        with open(path, 'rb') as fh:
            raw = fh.read()
    except OSError:
        raise Refused('ROSTER_UNREADABLE')
    if hashlib.sha256(raw).hexdigest() != want:
        raise Refused('ROSTER_DIGEST')
    try:
        lines = raw.decode('utf-8').split('\n')
    except UnicodeDecodeError:
        raise Refused('ROSTER_FORM')
    if lines[-1] != '':
        raise Refused('ROSTER_FORM')
    rows, prs, runs = [], set(), set()
    for ln in lines[:-1]:
        try:
            row = json.loads(ln)
        except ValueError:
            raise Refused('ROSTER_FORM')
        if form.row_problem(row) or form.canon(row) != ln:
            raise Refused('ROSTER_FORM')
        if row['pr'] in prs or row['run'] in runs:
            raise Refused('ROSTER_REPEAT')
        prs.add(row['pr'])
        runs.add(row['run'])
        rows.append(row)
    if len(rows) != nrows:
        raise Refused('ROSTER_ROWS')
    return rows


def api(raw, code):
    try:
        obj = json.loads(raw.decode('utf-8'))
    except (UnicodeDecodeError, ValueError):
        raise RowError(code)
    if not isinstance(obj, dict):
        raise RowError(code)
    return obj


def jobs_of(gate, run, attempt):
    """The attempt's job list, every job of that run and attempt. Kept in the gate's per-row cache for the producer."""
    listing = api(host(gate, 'jobs', lambda: gate.fetch_cached('repos/%s/actions/runs/%d/attempts/%d/jobs' % (form.REPO, run, attempt))),
                  'JOBS_FORM')
    jobs = listing.get('jobs')
    if not isinstance(jobs, list) or not all(isinstance(j, dict) for j in jobs):
        raise RowError('JOBS_FORM')
    if any(j.get('run_id') != run or j.get('run_attempt') != attempt for j in jobs):
        raise RowError('JOBS_FOREIGN')
    return jobs


def receipt(log, prod):
    """The one READ-RECEIPT payload of a read-job log, parsed in memory by the producer's own helpers, or None."""
    found = prod.tagged(prod.body_lines(log), b'READ-RECEIPT')
    if len(found) != 1:
        return None
    try:
        return prod.parse_payload(found[0][1])
    except prod.Refuse:
        return None


def run_now(row, gate, step='run'):
    """a (the run): the run as read now, a real host call each time. Returns its current run_attempt."""
    repo, run = form.REPO, row['run']
    r = api(host(gate, step, lambda: gate.fetch_cached('repos/%s/actions/runs/%d' % (repo, run))), 'RUN_FORM')
    if r.get('id') != run:
        raise RowError('RUN_NOT_THAT_ATTEMPT')
    if r.get('path') != form.WORKFLOW:
        raise RowError('RUN_NOT_AUTHORITATIVE')
    if r.get('event') != 'workflow_dispatch':
        raise RowError('RUN_NOT_DISPATCH')
    rrepo = r.get('repository') if isinstance(r.get('repository'), dict) else {}
    if rrepo.get('full_name') not in (None, repo):
        raise RowError('RUN_REPO')
    current = r.get('run_attempt')
    if not (form.is_int(current, 1) and current <= 50):
        raise RowError('RUN_FORM')
    return current


def hosted(jobs):
    """c. Every job of the attempt on the authoritative hosted group, as credit_batch.js eligibility() reads it (its
    "0|GitHub Actions" entry only). Returns the job-group receipt, or raises RUNNER_NOT_AUTHORITATIVE."""
    out = []
    for j in jobs:
        labels, group = j.get('labels'), (j.get('runner_group_id'), j.get('runner_group_name'))
        shadow = (isinstance(labels, list) and any(str(x) in SHADOW_POOLS for x in labels)
                  or str(j.get('runner_group_name')) in SHADOW_POOLS or j.get('runner_group_id') in SHADOW_GROUP_IDS)
        if (shadow or group != HOSTED_GROUP or isinstance(j.get('runner_group_id'), bool) or labels != [HOSTED_LABEL]
                or not form.is_str(j.get('runner_name'), HOSTED_NAME_RE)):
            raise RowError('RUNNER_NOT_AUTHORITATIVE')
        out.append({'id': j['id'], 'name': j['name'], 'labels': labels, 'runner_name': j['runner_name'],
                    'runner_group_id': j['runner_group_id'], 'runner_group_name': j['runner_group_name']})
    return sorted(out, key=lambda x: x['id'])


def check_attempt(row, attempt, gate):
    """a and b: the attempt, read and verified, and the workflow object at its head (both kept in the gate's cache: the
    producer reads them from memory). Returns the authenticated workflow object."""
    repo, run = form.REPO, row['run']
    r = api(host(gate, 'attempt', lambda: gate.fetch_cached('repos/%s/actions/runs/%d/attempts/%d' % (repo, run, attempt))), 'RUN_FORM')
    if r.get('id') != run or r.get('run_attempt') != attempt:
        raise RowError('RUN_NOT_THAT_ATTEMPT')
    if r.get('path') != form.WORKFLOW:
        raise RowError('RUN_NOT_AUTHORITATIVE')
    if r.get('event') != 'workflow_dispatch':
        raise RowError('RUN_NOT_DISPATCH')
    rrepo = r.get('repository') if isinstance(r.get('repository'), dict) else {}
    if rrepo.get('full_name') not in (None, repo):
        raise RowError('RUN_REPO')
    default = rrepo.get('default_branch')
    if default is None:
        default = api(host(gate, 'repo', lambda: gate.fetch('repos/' + repo)), 'RUN_FORM').get('default_branch')
    if not (isinstance(default, str) and default) or r.get('head_branch') != default:
        raise RowError('RUN_NOT_DEFAULT_BRANCH')
    if r.get('status') != 'completed' or r.get('conclusion') != 'success':
        raise RowError('RUN_NOT_SUCCESS')
    head = r.get('head_sha')
    if not form.is_str(head, form.H40):
        raise RowError('RUN_FORM')
    w = api(host(gate, 'contents', lambda: gate.fetch('repos/%s/contents/%s?ref=%s' % (repo, form.WORKFLOW, head))), 'RUN_FORM')
    blob = w.get('sha')
    if w.get('path') != form.WORKFLOW or w.get('type') != 'file' or blob not in PILOT_WORKFLOW_OBJECTS:
        raise RowError('WORKFLOW_NOT_PILOT')
    return blob


def derive(row, gate, prod):
    """The run's CURRENT attempt, bound only when its authority (a, b, c) passes from metadata BEFORE its one read log
    is fetched, its one receipt names this pr and head, and the run is still at that attempt after the log read.
    Returns ({attempt, check_job, read_job}, workflow object, job-group receipt)."""
    repo, run = form.REPO, row['run']
    attempt = run_now(row, gate)                     # a (the run): the current attempt, as read now
    blob = check_attempt(row, attempt, gate)         # a (that attempt) and b (the workflow object)
    jobs = jobs_of(gate, run, attempt)
    group = hosted(jobs)                             # c (the runner group), every job of the attempt
    ok = lambda name: [j.get('id') for j in jobs if j.get('name') == name and j.get('conclusion') == 'success']
    checks, reads = ok('check'), ok('read')
    if len(checks) != 1 or len(reads) != 1 or not all(form.is_int(x, 1) for x in checks + reads):
        raise RowError('NO_SUCCESSFUL_JOBS')
    # d (the head): the first receipt access of the row, for the one attempt that may be bound.
    p = receipt(host(gate, 'log', lambda: gate.fetch_cached('repos/%s/actions/jobs/%d/logs' % (repo, reads[0]))), prod)
    if p is None:
        raise RowError('RECEIPT_NOT_ONE')
    if p.get('pr') != row['pr'] or p.get('head') != row['head']:
        raise RowError('NO_MATCHING_ATTEMPT')
    if run_now(row, gate, 'rerun') != attempt:       # the run moved to another attempt between the reads
        raise RowError('RUN_ATTEMPT_MOVED')
    return {'attempt': attempt, 'check_job': checks[0], 'read_job': reads[0]}, blob, group


def produce_row(row, gate, prod, stage, producer):
    """One row: (derived, name, bytes) of its record, or RowError(code)."""
    gate.forget()
    d, blob, group = derive(row, gate, prod)         # a, b, c from metadata, then d: the current attempt only
    try:
        name, sha = host(gate, 'producer', lambda: prod.produce(form.REPO, str(row['pr']), str(row['run']), str(d['attempt']),
                                              str(d['read_job']), stage, fetch=gate.fetch, gated_blob=blob))
    except prod.Refuse as e:
        why = str(e)
        raise RowError(next((c for s, c in PRODUCER_CODES if s in why), 'PRODUCER_OTHER'))
    fp = os.path.join(stage, name)
    with open(fp, 'rb') as fh:
        data = fh.read()
    os.remove(fp)
    if hashlib.sha256(data).hexdigest() != sha:
        raise RowError('RECORD_DIGEST')
    try:
        rec = json.loads(data.decode('utf-8'))
    except (UnicodeDecodeError, ValueError):
        raise RowError('RECORD_NOT_JSON')
    if (form.canon(rec) + '\n').encode('utf-8') != data:
        raise RowError('RECORD_NOT_JSON')
    bad = form.record_problems(rec, row, dict(d, workflow=blob), name, producer)
    if bad:
        raise RowError('RECORD:' + bad[0])
    return dict(d, workflow=blob, jobs=group), name, data


def run_values():
    """This hosted run's own identity, from the runner (digits and hex only, else null)."""
    g = lambda k, rx: (os.environ.get(k) if re.fullmatch(rx, os.environ.get(k, '')) else None)
    return {'run_id': g('GITHUB_RUN_ID', r'[1-9][0-9]{0,19}'), 'run_attempt': g('GITHUB_RUN_ATTEMPT', r'[1-9][0-9]{0,3}'),
            'commit': g('GITHUB_SHA', r'[0-9a-f]{40}')}


def reemit(roster, roster_sha, nrows, size, index, producer, out, stage, gate=None, prod=None):
    """Returns (summary line, exit code). Raises Refused before anything is written."""
    if not (form.is_str(roster_sha, form.H64) and form.is_str(producer, form.H40)):
        raise Refused('INPUT_FORM')
    if not (form.is_int(size, 1) and size <= MAX_CHUNK and form.is_int(index, 0)):
        raise Refused('CHUNK_FORM')
    if not form.is_int(nrows, 1):
        raise Refused('ROSTER_ROWS')
    rows = load_roster(roster, roster_sha, nrows)
    first = size * index
    if first >= len(rows):
        raise Refused('CHUNK_OUT_OF_RANGE')
    part = rows[first:first + size]
    prod = prod or batch.load_producer()
    with open(os.path.join(HERE, 'credit-record.py'), 'rb') as fh:
        if prod.git_blob(fh.read()) != producer:
            raise Refused('PRODUCER_OBJECT')
    for d in (out, stage):
        if not os.path.isdir(d) or os.listdir(d):
            raise Refused('FOLDER_NOT_EMPTY')
    recdir = os.path.join(out, 'records')
    os.mkdir(recdir)
    gate = gate or RunGate()
    lines, listing, stopped, counts = [], [], False, {}
    for n, row in enumerate(part):
        i = first + n
        ident = {'i': i, 'pr': row['pr'], 'run': row['run']}
        code = None
        if stopped:
            code = 'HOST_STOPPED'
        else:
            try:
                d, name, data = produce_row(row, gate, prod, stage, producer)
            except HostStop:
                stopped, code = True, 'HOST_STOPPED'
            except RowError as e:
                code = str(e)
            except Exception:
                code = 'INTERNAL'
        for f in os.listdir(stage):       # a refused row's record never leaves the stage
            os.remove(os.path.join(stage, f))
        if code is None:
            fp = os.path.join(recdir, name)
            with open(fp, 'xb') as fh:
                fh.write(data)
            os.chmod(fp, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
            sha = hashlib.sha256(data).hexdigest()
            listing.append('%s %s\n' % (name, sha))
            lines.append(dict(ident, status='ok', name=name, sha256=sha, **d))
            counts['ok'] = counts.get('ok', 0) + 1
        else:
            lines.append(dict(ident, status='error', code=code))
            counts[code] = counts.get(code, 0) + 1
    # THE MANIFEST, by the landed batch tool's own writer (the hub's manifest form), from a list in the stage.
    listpath = os.path.join(stage, 'list.txt')
    with open(listpath, 'w', encoding='utf-8') as fh:
        fh.writelines(listing)
    said = []
    if batch.write_manifest(recdir, listpath, roster_sha, said.append) != 0:
        raise Refused('MANIFEST')
    os.remove(listpath)
    mname, msha = said[0].split(' ')[:2]
    os.rename(os.path.join(recdir, mname), os.path.join(out, mname))
    ok = counts.get('ok', 0)
    head = {'format': ROWS_FORMAT, 'form': 'CREDIT-RECORD-FORM-v6', 'roster_sha256': roster_sha, 'roster_rows': len(rows),
            'chunk_size': size, 'chunk_index': index, 'first': first, 'count': len(part), 'ok': ok,
            'errors': len(part) - ok, 'producer': producer, 'manifest': {'name': mname, 'sha256': msha},
            'tools': {f: prod.git_blob(open(os.path.join(HERE, f), 'rb').read())
                      for f in ('reemit.py', 'v6form.py', 'credit-record.py', 'credit-record-batch.py')},
            'reemit_run': run_values(), 'host_calls': gate.calls}
    body = ''.join(form.canon(x) + '\n' for x in [head] + lines).encode('utf-8')
    rname = 'REEMIT-ROWS.%s.%d.%d.jsonl' % (roster_sha[:12], size, index)
    with open(os.path.join(out, rname), 'xb') as fh:
        fh.write(body)
    os.chmod(os.path.join(out, rname), stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
    codes = ', '.join('%s %d' % kv for kv in sorted(counts.items()) if kv[0] != 'ok') or 'none'
    return ('REEMIT rows %d to %d of %d: ok %d, errors %d (%s); host calls %d; manifest %s %s' % (
        first, first + len(part) - 1, len(rows), ok, len(part) - ok, codes, gate.calls, mname, msha)), 0


def main(argv, out=print, **kw):
    a = dict(zip(argv[1::2], argv[2::2]))
    want = ('--roster', '--roster-sha256', '--rows', '--chunk-size', '--chunk-index', '--producer', '--out', '--stage')
    if len(argv) != 17 or sorted(a) != sorted(want):
        out('REFUSED: usage: reemit.py ' + ' '.join(w + ' <v>' for w in want))
        return 2
    try:
        nrows, size, index = (int(a[k]) if re.fullmatch(r'0|[1-9][0-9]{0,5}', a[k]) else -1
                              for k in ('--rows', '--chunk-size', '--chunk-index'))
        line, rc = reemit(a['--roster'], a['--roster-sha256'], nrows, size, index, a['--producer'], a['--out'], a['--stage'], **kw)
    except Refused as e:
        out('REFUSED: ' + str(e))
        return 2
    except Exception:
        out('REEMIT: internal error')
        return 1
    out(line)
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv))
