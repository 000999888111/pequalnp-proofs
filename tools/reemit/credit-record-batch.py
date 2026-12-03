"""tools/credit-record-batch.py: v6 credit records for a FIXED LIST of named cases, in ONE process, by the landed producer
tools/credit-record.py (imported unchanged; it is loaded from its own file so its code and its own git-object stamp stay
byte-identical).

  python3 -I -B tools/credit-record-batch.py [--dry-run] [--verify [--complete] [--manifest]] [--limit N] --packet <packet.json> <output folder>

Bookkeeping over a fixed list, not a search (operator ruling 30 Nov 14:04Z, law 14b): ONE process under the job tool.
INPUT   the credit packet, REQUIRED as --packet <file> (no default: the packet is not in the repository). Only rows whose
        'reader' is PLAIN or UNION are taken. Each gives pr, workflow (run id), attempt, checkJob. The READ job id is read
        from the attempt's own job list: the one successful job named 'read'; not exactly one refuses the case.
PACING  at most ONE host call per second, counted across the whole process: every gh call goes through one wrapper
        (Gate.fetch); Gate.calls is the total, printed at the end and at a stop. The job list of a case is fetched once and
        handed to the producer from memory (not a second call).
STOP    the first refusal of any case, any HTTP 403 or 429, or any other host error stops the WHOLE run: one line naming
        the case (pr, run) and the reason, exit 1, nothing after it runs. Host output is never printed.
OUTPUT  the producer's read-only record files in the output folder, and ONE list file CREDIT-REC-LIST.<first 12 hex of the
        packet's sha256>.txt, one line '<record file name> <sha256 of its exact bytes>' per record, in packet order.
RESUME  the existing list is validated FIRST, before any case runs; STOP WHOLE if a record name appears twice, a listed
        record file is missing, a listed file's sha256 differs from its line, or a record file in the folder has no list
        line. A listed case is never produced again. A case whose record is listed (hash matching, read-only) is skipped
        with no call.
READER  after the producer writes a record and BEFORE its list line is appended, the record's reader.decision, pr, run_id
        and run_attempt are compared with the packet row ('reader' PLAIN or UNION); a mismatch stops the whole run naming
        the case and both values; the record file stays on disk read-only and is NOT listed.
VERIFY  --verify (no host call): the folder's list against the packet one for one (see verify()); prints
        'VERIFIED N of N' or names every mismatch, exit 0 only on full agreement. Without --complete a partial but
        consistent folder says 'M of N present, all consistent' (exit 0); --complete requires every row.
MANIFEST --verify --complete --manifest (no host call; CREDIT-VALUE-SECOND-362, operator 1 Dec 04:12Z): ONLY after a full,
        complete verify, writes ONE read-only CREDIT-MANIFEST.<first 12 hex of its own sha256>.jsonl in the output folder,
        the hub's manifest form (credit_record.js manifestRecords): line 1 the header {format, form, count, packet_sha256},
        then one {name, sha256, bytes_b64} line per listed record in list order, canonical JSON. Every line's bytes are the
        record file's exact bytes and are re-hashed before writing. Prints '<manifest name> <sha256> <count>'. A manifest
        already in the folder with the same bytes is reported, never rewritten; one with other bytes stops.
LEFT OUT the dry run also counts the packet rows it does NOT take, by their 'reader' value (no_reader_job, ...): those have
        no reader receipt, so the hub's rule (GRANTED_LINE_KINDS: READ-RECEIPT only) keeps them held.
The packet is cross-checked against the host's job list: its checkJob, workflow and attempt must equal it, else STOP.
--limit N (N >= 1; any packet size: the 30 Nov cap of 198 was that packet's size) takes only the first N selected cases
in packet order, then stops cleanly (exit 0); finished cases count toward N, so a rerun with a larger N resumes past them
at zero calls (the operator's two halves: --limit <half>, then --limit <all>).
NO hub write of any kind. --dry-run lists the cases it WOULD do, with no host call.
"""
import base64, hashlib, importlib.util, json, os, stat, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
READERS = ('PLAIN', 'UNION')
MANIFEST_FORMAT = 'pnp.checker.credit-record-manifest/1'   # the hub's credit_record.js MANIFEST_FORMAT
MANIFEST_FORM = 'CREDIT-RECORD-FORM-v6'
MIN_GAP = 1.0   # seconds between two host calls


def load_producer(path=None):
    path = path or os.path.join(HERE, 'credit-record.py')
    spec = importlib.util.spec_from_file_location('credit_record_producer', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class Stop(Exception):
    """The whole run stops: one reason, no recovery."""


def raw_gh(path):
    """The one real host call: (returncode, stdout bytes, stderr bytes). Only the status class of stderr is ever used."""
    try:
        p = subprocess.run(['gh', 'api', path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return 127, b'', b''
    return p.returncode, p.stdout, p.stderr


class Gate:
    """Every gh call of the process goes through fetch(): paced, counted, classified. Injectable call, clock, sleep."""

    def __init__(self, call=raw_gh, clock=time.monotonic, sleep=time.sleep):
        self.call, self.clock, self.sleep = call, clock, sleep
        self.calls = 0
        self.last = None
        self.cache = {}

    def fetch(self, path):
        if path in self.cache:           # held from this case's own earlier call; not a host call
            return self.cache[path]
        return self._real(path)

    def _real(self, path):
        if self.last is not None:
            wait = self.last + MIN_GAP - self.clock()
            if wait > 0:
                self.sleep(wait)
        self.last = self.clock()
        self.calls += 1
        rc, out, err = self.call(path)
        if rc != 0:
            if b'HTTP 403' in err:
                raise Stop('HTTP 403 from the host')
            if b'HTTP 429' in err:
                raise Stop('HTTP 429 from the host')
            raise Stop('host error')
        return out

    def fetch_cached(self, path):
        out = self._real(path)
        self.cache[path] = out
        return out

    def forget(self):
        self.cache = {}


def left_out(packet):
    """The packet rows select() does not take, counted by their 'reader' value: {value: count}."""
    out = {}
    for r in packet['rows']:
        if r.get('reader') not in READERS:
            k = str(r.get('reader'))
            out[k] = out.get(k, 0) + 1
    return out


def select(packet):
    rows = [r for r in packet['rows'] if r.get('reader') in READERS]
    for r in rows:
        for f in ('pr', 'workflow', 'attempt', 'checkJob'):
            if not isinstance(r.get(f), int) or isinstance(r.get(f), bool):
                raise Stop('a selected row has no integer ' + f)
    return rows


def read_job_id(listing, run, attempt):
    """The one successful job named 'read' of the attempt's job list; not exactly one: None."""
    try:
        jobs = json.loads(listing.decode('utf-8'))['jobs']
        reads = [j for j in jobs if j.get('name') == 'read' and j.get('conclusion') == 'success']
    except Exception:
        return None
    if len(reads) != 1 or not isinstance(reads[0].get('id'), int):
        return None
    return reads[0]['id']


def cross_check(listing, run, attempt, check_job):
    """The packet against the host's own job list: exactly one successful job named 'check', its id equal to the packet's
    checkJob, and the listed jobs belonging to the packet's run and attempt. Returns a reason, or None when all agree."""
    try:
        jobs = json.loads(listing.decode('utf-8'))['jobs']
        checks = [j for j in jobs if j.get('name') == 'check' and j.get('conclusion') == 'success']
    except Exception:
        return 'the job list is not in the API form'
    if len(checks) != 1:
        return 'not exactly one successful check job in the attempt'
    for j in jobs:
        if j.get('run_id') != run or j.get('run_attempt') != attempt:
            return 'packet run %d attempt %d but the host list names run %s attempt %s' % (
                run, attempt, j.get('run_id'), j.get('run_attempt'))
    if checks[0].get('id') != check_job:
        return 'packet checkJob %d but the host list has check job %s' % (check_job, checks[0].get('id'))
    return None


def sha_of_file(path):
    with open(path, 'rb') as fh:
        return hashlib.sha256(fh.read()).hexdigest()


HEX64 = set('0123456789abcdef')


def record_name_prefix(prod, r):
    return 'CREDIT-REC.%s.%d.%d.%d.' % (prod.REPO.replace('/', '_'), r['pr'], r['workflow'], r['attempt'])


def read_list(listpath):
    """The list file, if any: (entries as [(name, sha)] in file order, problems). A malformed line is a problem."""
    entries, problems = [], []
    if not os.path.exists(listpath):
        return entries, problems
    with open(listpath, encoding='utf-8') as lh:
        lines = lh.read().splitlines()
    for n, ln in enumerate(lines, 1):
        parts = ln.split(' ')
        if len(parts) != 2 or not parts[0] or len(parts[1]) != 64 or set(parts[1]) - HEX64:
            problems.append('list line %d is not "<record file name> <64 hex>"' % n)
            continue
        entries.append((parts[0], parts[1]))
    return entries, problems


def record_problem(fp, r):
    """The record file against its packet row: pr, run_id, run_attempt and reader.decision. A reason, or None."""
    try:
        with open(fp, 'rb') as fh:
            rec = json.loads(fh.read().decode('utf-8'))
    except (OSError, ValueError):
        return 'the record file cannot be read as JSON'
    if not isinstance(rec, dict):
        return 'the record is not a JSON object'
    for fld, want in (('pr', r['pr']), ('run_id', r['workflow']), ('run_attempt', r['attempt'])):
        if rec.get(fld) != want:
            return 'record %s %r but packet %s %r' % (fld, rec.get(fld), fld, want)
    rd = rec.get('reader')
    got = rd.get('decision') if isinstance(rd, dict) else None
    if got != r['reader']:
        return 'reader decision %r but packet reader %r' % (got, r['reader'])
    return None


def record_files(outdir):
    return sorted(f for f in os.listdir(outdir) if f.startswith('CREDIT-REC.') and f.endswith('.json'))


def validate_list(outdir, listpath):
    """The existing list against the folder, before any case runs. Returns {name: sha}; raises Stop on any problem."""
    entries, problems = read_list(listpath)
    if problems:
        raise Stop('the list file is malformed: ' + problems[0])
    have = {}
    for name, sha in entries:
        if name in have:
            raise Stop('the list names the record %s twice' % name)
        have[name] = sha
    for name, sha in entries:
        fp = os.path.join(outdir, name)
        if not os.path.isfile(fp):
            raise Stop('the listed record %s is missing from the folder; a listed case is never produced again' % name)
        if sha_of_file(fp) != sha:
            raise Stop('the listed record %s has a sha256 that differs from its list line' % name)
    try:
        on_disk = record_files(outdir)
    except OSError:
        raise Stop('the output folder cannot be read')
    for f in on_disk:
        if f not in have:
            raise Stop('the record file %s is in the folder with no list line; never rewritten' % f)
    return have


def run_batch(rows, outdir, listpath, gate, prod, out=print):
    """Returns (done, skipped). Raises Stop with the reason and the case, after which nothing runs."""
    have = validate_list(outdir, listpath)
    done = skipped = 0
    for r in rows:
        pr, run, attempt = r['pr'], r['workflow'], r['attempt']
        case = 'pr %d run %d' % (pr, run)
        name = record_name_prefix(prod, r)
        pre = [f for f in have if f.startswith(name) and f.endswith('.json')]
        if pre:
            f = pre[0]
            fp = os.path.join(outdir, f)
            if len(pre) != 1 or os.stat(fp).st_mode & (stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH):
                raise Stop('%s: a listed record is not exactly one read-only file; never rewritten' % case)
            bad = record_problem(fp, r)
            if bad:
                raise Stop('%s: listed record disagrees with the packet: %s' % (case, bad))
            skipped += 1
            continue
        gate.forget()
        try:
            listing = gate.fetch_cached('repos/%s/actions/runs/%d/attempts/%d/jobs' % (prod.REPO, run, attempt))
            bad = cross_check(listing, run, attempt, r['checkJob'])
            if bad:
                raise Stop('%s: packet and host disagree: %s' % (case, bad))
            job = read_job_id(listing, run, attempt)
            if job is None:
                raise Stop('%s: not exactly one successful read job in the attempt' % case)
            try:
                fname, sha = prod.produce(prod.REPO, str(pr), str(run), str(attempt), str(job), outdir, fetch=gate.fetch)
            except prod.Refuse as e:
                raise Stop('%s: producer refused: %s' % (case, e))
            bad = record_problem(os.path.join(outdir, fname), r)
            if bad:   # the record stays on disk read-only for the reader; it is NOT listed
                raise Stop('%s: %s (record %s not listed)' % (case, bad, fname))
        except Stop as e:
            msg = str(e)
            raise Stop(msg if msg.startswith(case) else '%s: %s' % (case, msg))
        with open(listpath, 'a', encoding='utf-8') as fh:
            fh.write('%s %s\n' % (fname, sha))
            fh.flush()
            os.fsync(fh.fileno())
        have[fname] = sha
        done += 1
    return done, skipped


def verify(rows, outdir, listpath, prod, complete=False, out=print):
    """--verify: NO host call. The list against the packet's rows one for one. Returns the exit code."""
    problems = []
    entries, bad_lines = read_list(listpath)
    problems += bad_lines
    by_name, seen = {}, {}
    for name, sha in entries:
        seen[name] = seen.get(name, 0) + 1
        by_name[name] = sha
    for name, n in sorted(seen.items()):
        if n > 1:
            problems.append('record %s has %d lines' % (name, n))
    matched = set()
    prefixes = [(record_name_prefix(prod, r), r) for r in rows]
    for name in sorted(by_name):
        owners = [(pf, r) for pf, r in prefixes if name.startswith(pf) and name.endswith('.json')]
        if len(owners) != 1:
            problems.append('line for %s is outside the packet rows' % name)
            continue
        pf, r = owners[0]
        case = 'pr %d run %d' % (r['pr'], r['workflow'])
        if pf in matched:
            problems.append('%s has more than one line' % case)
            continue
        matched.add(pf)
        fp = os.path.join(outdir, name)
        if not os.path.isfile(fp):
            problems.append('%s: listed file %s is missing' % (case, name))
            continue
        if sha_of_file(fp) != by_name[name]:
            problems.append('%s: file %s does not hash to its line' % (case, name))
            continue
        bad = record_problem(fp, r)
        if bad:
            problems.append('%s: %s' % (case, bad))
    try:
        for f in record_files(outdir):
            if f not in by_name:
                problems.append('record file %s has no list line' % f)
    except OSError:
        problems.append('the output folder cannot be read')
    present = len(matched)
    if complete:
        for pf, r in prefixes:
            if pf not in matched:
                problems.append('pr %d run %d has no line' % (r['pr'], r['workflow']))
    for p in problems:
        out('MISMATCH: ' + p)
    if problems:
        out('NOT VERIFIED: %d mismatches; present %d of %d; host calls 0' % (len(problems), present, len(rows)))
        return 1
    if present == len(rows):
        out('VERIFIED %d of %d' % (present, len(rows)))
    else:
        out('%d of %d present, all consistent' % (present, len(rows)))
    return 0


def write_manifest(outdir, listpath, digest, out):
    """One CREDIT-MANIFEST file from the verified list (see MANIFEST). Exit code."""
    try:
        lines = [l.split(' ') for l in open(listpath, encoding='utf-8').read().splitlines() if l]
    except OSError:
        out('STOP: the list cannot be read')
        return 1
    body = []
    for name, sha in lines:
        b = open(os.path.join(outdir, name), 'rb').read()
        if hashlib.sha256(b).hexdigest() != sha:
            out('STOP: %s does not hash to its list line' % name)
            return 1
        body.append(json.dumps({'name': name, 'sha256': sha, 'bytes_b64': base64.b64encode(b).decode('ascii')},
                               sort_keys=True, separators=(',', ':')))
    head = json.dumps({'format': MANIFEST_FORMAT, 'form': MANIFEST_FORM, 'count': len(body), 'packet_sha256': digest},
                      sort_keys=True, separators=(',', ':'))
    data = ('\n'.join([head] + body) + '\n').encode('utf-8')
    sha = hashlib.sha256(data).hexdigest()
    name = 'CREDIT-MANIFEST.%s.jsonl' % sha[:12]
    fp = os.path.join(outdir, name)
    if os.path.exists(fp):
        if sha_of_file(fp) != sha:
            out('STOP: %s exists with other bytes' % name)
            return 1
        out('%s %s %d (already present, not rewritten)' % (name, sha, len(body)))
        return 0
    with open(fp, 'xb') as f:
        f.write(data)
    os.chmod(fp, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
    out('%s %s %d' % (name, sha, len(body)))
    return 0


def main(argv, gate=None, prod=None, out=print):
    args = list(argv[1:])
    dry = '--dry-run' in args
    do_verify = '--verify' in args
    complete = '--complete' in args
    manifest = '--manifest' in args
    args = [a for a in args if a not in ('--dry-run', '--verify', '--complete', '--manifest')]
    if manifest and not (do_verify and complete):
        out('STOP: --manifest is written only after --verify --complete')
        return 1
    packet = None
    if '--packet' in args:
        i = args.index('--packet')
        if i + 1 >= len(args):
            out('STOP: --packet needs a file')
            return 1
        packet = args[i + 1]
        del args[i:i + 2]
    if packet is None:
        out('STOP: --packet <file> is required (the credit packet is not in the repository)')
        return 1
    limit = None
    if '--limit' in args:
        i = args.index('--limit')
        try:
            limit = int(args[i + 1])
            del args[i:i + 2]
            assert 1 <= limit
        except (IndexError, ValueError, AssertionError):
            out('STOP: --limit needs a positive integer')
            return 1
    try:
        with open(packet, 'rb') as ph:
            raw = ph.read()
        pk = json.loads(raw)
        rows = select(pk)
        dropped = left_out(pk)
    except Stop as e:
        out('STOP: ' + str(e))
        return 1
    except (OSError, ValueError, KeyError):
        out('STOP: the packet cannot be read')
        return 1
    if limit is not None and not do_verify:
        rows = rows[:limit]
    digest = hashlib.sha256(raw).hexdigest()
    if dry and not do_verify:
        for r in rows:
            out('would do: pr %d run %d attempt %d' % (r['pr'], r['workflow'], r['attempt']))
        out('selected %d cases (PLAIN %d, UNION %d); host calls 0' % (
            len(rows), sum(r['reader'] == 'PLAIN' for r in rows), sum(r['reader'] == 'UNION' for r in rows)))
        out('left out, no reader receipt, held by the hub\'s rule: %d (%s)' % (
            sum(dropped.values()), ', '.join('%s %d' % kv for kv in sorted(dropped.items())) or 'none'))
        return 0
    if len(args) != 1:
        out('STOP: usage: credit-record-batch.py [--dry-run] [--verify [--complete]] [--limit N] --packet <packet> <output folder>')
        return 1
    outdir = args[0]
    if not os.path.isdir(outdir):
        out('STOP: the output folder does not exist')
        return 1
    prod = prod or load_producer()
    listpath = os.path.join(outdir, 'CREDIT-REC-LIST.%s.txt' % digest[:12])
    if do_verify:
        rc = verify(rows, outdir, listpath, prod, complete, out)
        if rc != 0 or not manifest:
            return rc
        return write_manifest(outdir, listpath, digest, out)
    gate = gate or Gate()
    try:
        done, skipped = run_batch(rows, outdir, listpath, gate, prod, out)
    except Stop as e:
        out('STOP: %s; total host calls %d' % (e, gate.calls))
        return 1
    out('done %d records, skipped %d, of %d cases; total host calls %d' % (done, skipped, len(rows), gate.calls))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
