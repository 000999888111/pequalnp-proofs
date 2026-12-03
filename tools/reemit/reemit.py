"""tools/reemit/reemit.py: re-emit the checker's v6 credit records for one chunk of a frozen roster, INSIDE a hosted run
(.github/workflows/reemit-v6.yml). Standard library only.

  python3 -I -B -S tools/reemit/reemit.py --roster <roster.jsonl> --roster-sha256 <64 hex> --chunk-size <n>
      --chunk-index <i> --producer <40 hex> --out <empty folder> --stage <empty folder>

THE PRODUCER is tools/reemit/credit-record.py, byte-identical to open-goat/pequalnp tools/credit-record.py (its git
object is the record's `producer` and must equal --producer), driven through the landed batch tool's paced host gate
(tools/reemit/credit-record-batch.py Gate: one call a second, every call counted, host output never printed).
THE ROSTER is refused whole (exit 2, nothing written) unless its sha256 is --roster-sha256, every line is a canonical
JSON row of v6form.ROW_KEYS (pr, run, unit, kind, path, head: founder seat ruling hub 6b1189d996), and no pr and no
run repeats. The chunk is rows [i*n, i*n+n): chunks of one size are disjoint by construction. n is at most MAX_CHUNK
(the hosted token's hourly call budget at six calls a row for a one-attempt run).
PER ROW, each check a typed code (CODES), the first that fails is the row's one error:
  DERIVE (derive): the run is read and must be of the authoritative workflow, workflow_dispatch, of this repository;
  every attempt's job list is read; an attempt is a candidate when it has exactly one successful 'check' job and
  exactly one successful 'read' job (none: NO_SUCCESSFUL_JOBS); a candidate's read-job log is read in memory and
  matches when its one READ-RECEIPT line names this pr and this head (none: NO_MATCHING_ATTEMPT, or RECEIPT_NOT_ONE
  when a candidate's log had no single readable receipt; more than one: AMBIGUOUS_ATTEMPT). The matching attempt
  gives the attempt and the check and read job ids; the reader decision is that receipt's own.
  VERIFY: the chosen attempt is read and must be that run and attempt, on the default branch, completed with
  success, its job list naming only that run and attempt; then the producer runs on the read job (it re-reads
  nothing: every answer comes from the gate's cache) and its refusal is mapped to a code; then the record must pass
  v6form.record_problems: the hub's v6 form, the accepted head equal to the roster head, the kind, k (derived), path
  and unit equal to the roster's, the attempt and job ids equal to the derived ones, a cleared reader decision, the
  strict receipt shape and the pinned producer.
A host 403 or 429 stops the chunk: every row after it is HOST_STOPPED. Any other host error is the row's HOST_ERROR.
OUTPUT in --out, and nothing else:
  records/CREDIT-REC.<...>.json            each passing row's record, the producer's exact bytes, read-only
  CREDIT-MANIFEST.<12 hex>.jsonl           the hub's manifest form (credit_record.js manifestRecords), written by the
                                           landed batch tool's write_manifest; packet_sha256 is the roster's sha256
  REEMIT-ROWS.<12 hex roster>.<n>.<i>.jsonl  one header line, then one typed line per roster row of the chunk:
                                           {i, pr, run, status "ok", attempt, check_job, read_job, name, sha256}
                                           or {i, pr, run, status "error", code}
The log, the run JSON and the receipt line are held in memory only and never printed, logged or written; a refused
row's record is deleted from the stage. Prints ONE line of counts and codes. Exit 0 when the artifact is written.
"""
import hashlib, importlib.util, json, os, re, stat, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MAX_CHUNK = 120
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
    'NO_MATCHING_ATTEMPT', 'RECEIPT_NOT_ONE', 'AMBIGUOUS_ATTEMPT',
    'PRODUCER_OTHER', 'RECORD_NOT_JSON', 'RECORD_DIGEST', 'HOST_ERROR', 'HOST_STOPPED', 'INTERNAL'}
CODE_RE = re.compile(r'[A-Z][A-Z0-9_]*(:[a-z0-9_.]+)?')   # a CODES member, or RECORD:<form field>


class Refused(Exception):
    """The whole chunk is refused before anything is written."""


class RowError(Exception):
    pass


class HostStop(Exception):
    pass


class RunGate(batch.Gate):
    """The landed gate, plus a run-long cache of the answers that do not change within a run: the repository, a
    compare of the default branch with a run head, and the workflow file at a commit."""

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.keep = {}

    def fetch(self, path):
        if path in self.keep:
            return self.keep[path]
        if path == 'repos/' + form.REPO or '/compare/' in path or '/contents/' in path:
            out = self._real(path)
            self.keep[path] = out
            return out
        return super().fetch(path)


def host(fn):
    """A gate call; a 403 or 429 stops the chunk, any other host error is the row's."""
    try:
        return fn()
    except batch.Stop as e:
        if 'HTTP 403' in str(e) or 'HTTP 429' in str(e):
            raise HostStop()
        raise RowError('HOST_ERROR')


def load_roster(path, want):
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
    listing = api(host(lambda: gate.fetch_cached('repos/%s/actions/runs/%d/attempts/%d/jobs' % (form.REPO, run, attempt))),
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


def derive(row, gate, prod):
    """{attempt, check_job, read_job} of the one attempt whose read job's receipt names this pr and head."""
    repo, run = form.REPO, row['run']
    r = api(host(lambda: gate.fetch_cached('repos/%s/actions/runs/%d' % (repo, run))), 'RUN_FORM')
    if r.get('id') != run:
        raise RowError('RUN_NOT_THAT_ATTEMPT')
    if r.get('path') != form.WORKFLOW:
        raise RowError('RUN_NOT_AUTHORITATIVE')
    if r.get('event') != 'workflow_dispatch':
        raise RowError('RUN_NOT_DISPATCH')
    rrepo = r.get('repository') if isinstance(r.get('repository'), dict) else {}
    if rrepo.get('full_name') not in (None, repo):
        raise RowError('RUN_REPO')
    last = r.get('run_attempt')
    if not (form.is_int(last, 1) and last <= 50):
        raise RowError('RUN_FORM')
    candidates, matches, unreadable = 0, [], 0
    for attempt in range(1, last + 1):
        jobs = jobs_of(gate, run, attempt)
        ok = lambda name: [j.get('id') for j in jobs if j.get('name') == name and j.get('conclusion') == 'success']
        checks, reads = ok('check'), ok('read')
        if len(checks) != 1 or len(reads) != 1 or not all(form.is_int(x, 1) for x in checks + reads):
            continue
        candidates += 1
        p = receipt(host(lambda: gate.fetch_cached('repos/%s/actions/jobs/%d/logs' % (repo, reads[0]))), prod)
        if p is None:
            unreadable += 1
        elif p.get('pr') == row['pr'] and p.get('head') == row['head']:
            matches.append({'attempt': attempt, 'check_job': checks[0], 'read_job': reads[0]})
    if not candidates:
        raise RowError('NO_SUCCESSFUL_JOBS')
    if len(matches) > 1:
        raise RowError('AMBIGUOUS_ATTEMPT')
    if not matches:
        raise RowError('RECEIPT_NOT_ONE' if unreadable else 'NO_MATCHING_ATTEMPT')
    return matches[0]


def check_attempt(row, d, gate):
    """The chosen attempt, read and verified (kept in the gate's cache: the producer reads it from memory)."""
    repo, run, attempt = form.REPO, row['run'], d['attempt']
    r = api(host(lambda: gate.fetch_cached('repos/%s/actions/runs/%d/attempts/%d' % (repo, run, attempt))), 'RUN_FORM')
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
        default = api(host(lambda: gate.fetch('repos/' + repo)), 'RUN_FORM').get('default_branch')
    if not (isinstance(default, str) and default) or r.get('head_branch') != default:
        raise RowError('RUN_NOT_DEFAULT_BRANCH')
    if r.get('status') != 'completed' or r.get('conclusion') != 'success':
        raise RowError('RUN_NOT_SUCCESS')


def produce_row(row, gate, prod, stage, producer):
    """One row: (derived, name, bytes) of its record, or RowError(code)."""
    gate.forget()
    d = derive(row, gate, prod)
    check_attempt(row, d, gate)
    try:
        name, sha = host(lambda: prod.produce(form.REPO, str(row['pr']), str(row['run']), str(d['attempt']),
                                              str(d['read_job']), stage, fetch=gate.fetch))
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
    bad = form.record_problems(rec, row, d, name, producer)
    if bad:
        raise RowError('RECORD:' + bad[0])
    return d, name, data


def run_values():
    """This hosted run's own identity, from the runner (digits and hex only, else null)."""
    g = lambda k, rx: (os.environ.get(k) if re.fullmatch(rx, os.environ.get(k, '')) else None)
    return {'run_id': g('GITHUB_RUN_ID', r'[1-9][0-9]{0,19}'), 'run_attempt': g('GITHUB_RUN_ATTEMPT', r'[1-9][0-9]{0,3}'),
            'commit': g('GITHUB_SHA', r'[0-9a-f]{40}')}


def reemit(roster, roster_sha, size, index, producer, out, stage, gate=None, prod=None):
    """Returns (summary line, exit code). Raises Refused before anything is written."""
    if not (form.is_str(roster_sha, form.H64) and form.is_str(producer, form.H40)):
        raise Refused('INPUT_FORM')
    if not (form.is_int(size, 1) and size <= MAX_CHUNK and form.is_int(index, 0)):
        raise Refused('CHUNK_FORM')
    rows = load_roster(roster, roster_sha)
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
    want = ('--roster', '--roster-sha256', '--chunk-size', '--chunk-index', '--producer', '--out', '--stage')
    if len(argv) != 15 or sorted(a) != sorted(want):
        out('REFUSED: usage: reemit.py ' + ' '.join(w + ' <v>' for w in want))
        return 2
    try:
        size, index = (int(a[k]) if re.fullmatch(r'0|[1-9][0-9]{0,5}', a[k]) else -1
                       for k in ('--chunk-size', '--chunk-index'))
        line, rc = reemit(a['--roster'], a['--roster-sha256'], size, index, a['--producer'], a['--out'], a['--stage'], **kw)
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
