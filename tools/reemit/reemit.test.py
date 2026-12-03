"""tools/reemit/reemit.test.py: the bounded pilot re-emit and its verifier on fixtures only, NO network.

  python3 -I -B tools/reemit/reemit.test.py

The host is a dict of fixture answers built from the two real v6 records in tools/reemit/fixtures (the hub's own test
fixtures) plus synthetic surplus cases. Every log and host answer carries MARKER outside the receipt line; no output
file, no ledger and no printed line may ever contain it.
"""
import copy, hashlib, importlib.util, io, json, os, shutil, subprocess, sys, tempfile, textwrap, unittest

HERE = os.path.dirname(os.path.abspath(__file__))


def load(modname, filename):
    spec = importlib.util.spec_from_file_location(modname, os.path.join(HERE, filename))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


reemit = load('reemit', 'reemit.py')
verifier = load('verify_artifact', 'verify-artifact.py')
form = reemit.form
prod = reemit.batch.load_producer()
PRODUCER = prod.git_blob(open(os.path.join(HERE, 'credit-record.py'), 'rb').read())
REPO = form.REPO
MARKER = 'CONTRIBUTOR-MARKER-9f1c2e'
FIX = sorted(os.path.join(HERE, 'fixtures', f) for f in os.listdir(os.path.join(HERE, 'fixtures')))
PILOT = sorted(reemit.PILOT_WORKFLOW_OBJECTS)
LIVE = '55be704a4ff4116266e3013a9ddb1eeddb96f837'
RUN_ID, RUN_ATTEMPT = '9000000001', '1'        # the named hosted re-emit run the ledger header must state
os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_RUN_ATTEMPT'] = RUN_ID, RUN_ATTEMPT
os.environ['GITHUB_SHA'] = 'c' * 40
HOSTED = {'labels': ['ubuntu-24.04'], 'runner_group_id': 0, 'runner_group_name': 'GitHub Actions'}


def original(i):
    with open(FIX[i], 'rb') as fh:
        return json.loads(fh.read())


def fixture(i, blob=LIVE):
    """A real v6 record whose run is served as having run a pilot workflow object (the fixtures ran 45d8ad44)."""
    r = original(i)
    r['workflow_blob'] = blob
    return r


def surplus_record(blob=LIVE):
    """A synthetic ordinary second: fixture 0 moved to kind surplus, an L_ path, k null, a run after the RD cutoff."""
    r = fixture(0)
    p = r['payload']
    path = 'lean/PEqualNP/Outside/L_meta_70768.lean'
    pr, run, cj, rj = 90001, 47000000001, 150000000001, 150000000002
    p.update(pr=pr, run_id=run, path=path)
    p['check'].update(pr=pr, file=path, kind='surplus')
    r.update(pr=pr, run_id=run, job_id=rj, read_job_id=rj, check_job_id=cj, path=path, kind='surplus', k=None,
             workflow_blob=blob, run_started_at='2026-12-02T10:00:00Z', check_completed_at='2026-12-02T10:05:00Z',
             run_updated_at='2026-12-02T10:07:00Z', payload=p)
    return r


def row_of(r):
    """The roster row the Mac holds: six keys (founder seat ruling hub 6b1189d996)."""
    return {'pr': r['pr'], 'run': r['run_id'], 'unit': r['gap'], 'kind': 'surplus' if r['kind'] == 'surplus' else 'check',
            'path': r['path'], 'head': r['head']}


def attempt_of(r, attempt, head=None):
    """Another attempt of the same run: its own job ids, its receipt naming that attempt (and `head`, when given)."""
    r = copy.deepcopy(r)
    cj, rj = r['check_job_id'] + 10 * attempt, r['read_job_id'] + 10 * attempt
    r.update(run_attempt=attempt, check_job_id=cj, read_job_id=rj, job_id=rj)
    r['payload'].update(run_attempt=attempt)
    if head:
        r['payload']['head'] = r['payload']['check']['head'] = r['head'] = head
    return r


def derived_of(r):
    return {'attempt': r['run_attempt'], 'check_job': r['check_job_id'], 'read_job': r['read_job_id']}


def stamp(t, line):
    return ('%s.1234567Z %s' % (t[:-1], line)).encode('utf-8')


class Host:
    """The fixture host: path -> answer bytes; a path not served answers HTTP 404. Records every path requested.
    A job log is served as the real endpoint does: the API answers `redirect` (302 by default) to a signed blob URL
    (`location`, when set, picks it), and the blob answers 401 to any request carrying the token, else the log bytes
    (or `blob_status`, when set)."""

    API = 'https://api.github.com/'

    def __init__(self):
        self.served, self.fail, self.calls, self.blob_calls, self.blobs = {}, {}, [], [], {}
        self.redirect, self.location, self.blob_status = 302, None, None

    def http(self, url, auth):
        if url.startswith(self.API):
            path = url[len(self.API):]
            self.calls.append(path)
            if not auth:
                return 401, {}, b''
            if path not in self.served:
                return 404, {}, b''
            loc = (self.location(path) if self.location else
                   'https://productionresultssa14.blob.core.windows.net/actions-results/%s?sig=%s'
                   % (hashlib.sha1(path.encode()).hexdigest(), MARKER))
            if loc:
                self.blobs[loc] = self.served[path]
            return self.redirect, ({'location': loc} if loc else {}), b''
        self.blob_calls.append(url)
        if auth:
            return 401, {}, b''
        if self.blob_status:
            return self.blob_status, {}, b''
        return (200, {}, self.blobs[url]) if url in self.blobs else (404, {}, b'')

    def add(self, r, receipt_lines=None):
        run, att, repo = r['run_id'], r['run_attempt'], REPO
        line = 'READ-RECEIPT ' + form.canon(r['payload'])
        receipts = receipt_lines if receipt_lines is not None else [line]
        log = b'\n'.join([b'\xef\xbb\xbf' + stamp(r['run_started_at'], '##[group]Run read ' + MARKER),
                          stamp(r['run_started_at'], MARKER + ' a line the reader printed'),
                          *[stamp(r['run_updated_at'], x) for x in receipts],
                          stamp(r['run_updated_at'], 'Post job cleanup. ' + MARKER)]) + b'\n'
        runj = {'id': run, 'run_attempt': att, 'path': form.WORKFLOW, 'event': 'workflow_dispatch',
                'head_sha': r['run_head_sha'], 'head_branch': 'main', 'status': 'completed', 'conclusion': 'success',
                'created_at': r['run_started_at'], 'run_started_at': r['run_started_at'], 'updated_at': r['run_updated_at'],
                'display_title': MARKER, 'head_commit': {'message': MARKER},
                'repository': {'full_name': repo, 'default_branch': 'main'}}
        job = lambda i, name, start, end: dict(HOSTED, id=i, name=name, run_id=run, run_attempt=att, status='completed',
                                               conclusion='success', started_at=start, completed_at=end,
                                               runner_name='GitHub Actions %d' % (1000 + i % 1000), steps=[{'name': MARKER}])
        jobs = {'jobs': [job(r['check_job_id'], 'check', r['run_started_at'], r['check_completed_at']),
                         job(r['read_job_id'], 'read', r['check_completed_at'], r['run_updated_at'])]}
        s = self.served
        top = s.setdefault('repos/%s/actions/runs/%d' % (repo, run), dict(runj))
        top['run_attempt'] = max(top['run_attempt'], att)
        s['repos/%s/actions/runs/%d/attempts/%d' % (repo, run, att)] = runj
        s['repos/%s/actions/runs/%d/attempts/%d/jobs' % (repo, run, att)] = jobs
        s['repos/%s/compare/main...%s' % (repo, r['run_head_sha'])] = {'status': 'behind', 'ahead_by': 0}
        s['repos/%s/contents/%s?ref=%s' % (repo, form.WORKFLOW, r['run_head_sha'])] = {
            'path': form.WORKFLOW, 'type': 'file', 'sha': r['workflow_blob']}
        s['repos/%s/actions/jobs/%d/logs' % (repo, r['read_job_id'])] = log
        return self

    def call(self, path):
        self.calls.append(path)
        if path in self.fail:
            return 1, b'', self.fail[path]
        if path not in self.served:
            return 1, b'', b'gh: Not Found (HTTP 404)'
        v = self.served[path]
        return 0, (v if isinstance(v, bytes) else json.dumps(v).encode('utf-8')), b''


class Case(unittest.TestCase):
    printed = []

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix='reemit-test-')
        self.out, self.stage = os.path.join(self.tmp, 'out'), os.path.join(self.tmp, 'stage')
        os.mkdir(self.out)
        os.mkdir(self.stage)

    def tearDown(self):
        for root, dirs, files in os.walk(self.tmp):
            for f in files:
                with open(os.path.join(root, f), 'rb') as fh:
                    self.assertNotIn(MARKER.encode(), fh.read(), 'MARKER reached an output file')
        for ln in Case.printed:
            self.assertNotIn(MARKER, ln)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def roster(self, rows, name='roster.jsonl'):
        data = ''.join(form.canon(r) + '\n' for r in rows).encode('utf-8')
        p = os.path.join(self.tmp, name)
        with open(p, 'wb') as fh:
            fh.write(data)
        return p, hashlib.sha256(data).hexdigest()

    def run_chunk(self, host, rows, size=120, index=0, out=None):
        path, sha = self.roster(rows)
        gate = reemit.RunGate(call=host.call, clock=lambda: 0.0, sleep=lambda s: None)
        gate.http = host.http
        said = []
        rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', sha, '--rows', str(len(rows)),
                          '--chunk-size', str(size),
                          '--chunk-index', str(index), '--producer', PRODUCER, '--out', out or self.out,
                          '--stage', self.stage], out=said.append, gate=gate)
        Case.printed += said
        return rc, said, path, sha

    def ledger(self, out=None):
        out = out or self.out
        name = [n for n in os.listdir(out) if n.startswith('REEMIT-ROWS.')][0]
        lines = [json.loads(x) for x in open(os.path.join(out, name), encoding='utf-8').read().splitlines()]
        return lines[0], lines[1:]

    def codes(self):
        return [ln.get('code', 'ok') for ln in self.ledger()[1]]

    def verify(self, sha, roster, out=None, run_id=RUN_ID, run_attempt=RUN_ATTEMPT, producer=PRODUCER):
        said = []
        rc = verifier.main(['v', '--dir', out or self.out, '--roster', roster, '--roster-sha256', sha, '--producer',
                            producer, '--run-id', run_id, '--run-attempt', run_attempt], out=said.append)
        Case.printed += said
        return rc, said[0]


class Parser(Case):
    def test_real_fixtures_reproduce_their_records(self):
        """The two real v6 records re-emitted from their receipts: every field equal but the log digest (a fixture
        log), the producer object (the pilot copy), the production time and the workflow object (served as a pilot
        object here)."""
        host = Host()
        recs = [fixture(0), fixture(1)]
        for r in recs:
            host.add(r)
        rc, said, path, sha = self.run_chunk(host, [row_of(r) for r in recs])
        self.assertEqual(rc, 0, said)
        self.assertEqual(self.codes(), ['ok', 'ok'])
        self.assertEqual([{f: ln[f] for f in ('attempt', 'check_job', 'read_job')} for ln in self.ledger()[1]],
                         [derived_of(r) for r in recs])
        for r in recs:
            name = 'CREDIT-REC.%s.%d.%d.%d.%d.json' % (REPO.replace('/', '_'), r['pr'], r['run_id'], r['run_attempt'], r['job_id'])
            got = json.loads(open(os.path.join(self.out, 'records', name), 'rb').read())
            self.assertEqual(got['payload_sha256'], r['payload_sha256'])
            self.assertEqual(got['producer'], PRODUCER)
            self.assertEqual(got['workflow_blob'], LIVE)
            want = original(recs.index(r))
            for f in ('log_sha256', 'producer', 'produced_at', 'workflow_blob'):
                got.pop(f), want.pop(f)
            self.assertEqual(got, want)
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_surplus_ordinary_second(self):
        r = surplus_record()
        rc, said, path, sha = self.run_chunk(Host().add(r), [row_of(r)])
        self.assertEqual(self.codes(), ['ok'], said)
        name = os.listdir(os.path.join(self.out, 'records'))[0]
        got = json.loads(open(os.path.join(self.out, 'records', name), 'rb').read())
        self.assertEqual((got['kind'], got['k'], got['path'], got['missing']), ('surplus', None, r['path'], []))
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_surplus_on_the_live_workflow_object(self):
        """authoritative.yml 55be704a (live since 1 Dec 12:28Z, so every surplus receipt run) is in the producer's
        RD_WORKFLOW_BLOBS since 59b6599aee (producer 21f6d839): its surplus run produces a record."""
        r = surplus_record(blob='55be704a4ff4116266e3013a9ddb1eeddb96f837')
        rc, said, path, sha = self.run_chunk(Host().add(r), [row_of(r)])
        self.assertEqual(self.codes(), ['ok'], said)
        name = os.listdir(os.path.join(self.out, 'records'))[0]
        got = json.loads(open(os.path.join(self.out, 'records', name), 'rb').read())
        self.assertEqual((got['kind'], got['k'], got['workflow_blob'], got['producer']),
                         ('surplus', None, '55be704a4ff4116266e3013a9ddb1eeddb96f837', PRODUCER))
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_workflow_object_outside_the_pilot(self):
        """Any object but the four is refused by the gate, before the producer: an unknown one, ceef48b0 (in the landed
        producer's own list) and 45d8ad44 (the fixtures' own)."""
        for blob in ('0123456789abcdef0123456789abcdef01234567', 'ceef48b058087ed09062fa84d26bd57320e37b0c',
                     '45d8ad449ee9af2c870b0c8074b46740e5bb8d1c'):
            r = surplus_record(blob=blob)
            out = tempfile.mkdtemp(dir=self.tmp)
            self.run_chunk(Host().add(r), [row_of(r)], out=out)
            self.assertEqual([ln['code'] for ln in self.ledger(out)[1]], ['WORKFLOW_NOT_PILOT'], blob)

    def test_without_the_gate_the_producer_still_refuses_the_four(self):
        """The copy's rule is the landed one: called with no gated_blob it refuses a run on 55be704a, so only the
        gate's per-run authentication admits it."""
        r = surplus_record()
        host = Host().add(r)
        gate = reemit.RunGate(call=host.call, clock=lambda: 0.0, sleep=lambda s: None)
        gate.http = host.http
        with self.assertRaises(prod.Refuse) as e:
            prod.produce(REPO, str(r['pr']), str(r['run_id']), '1', str(r['read_job_id']), self.stage, fetch=gate.fetch)
        self.assertIn('not in RD_PRODUCERS', str(e.exception))
        with self.assertRaises(prod.Refuse):
            prod.produce(REPO, str(r['pr']), str(r['run_id']), '1', str(r['read_job_id']), self.stage,
                         fetch=gate.fetch, gated_blob='d16d88e73f763a7c9717f59c50f36236cd818c10')
        self.assertEqual(os.listdir(self.stage), [])


def refused(test, mutate_host=None, mutate_row=None, receipt_lines=None, record=None):
    r = record or fixture(0)
    host = Host().add(r, receipt_lines=receipt_lines(r) if receipt_lines else None)
    row = row_of(r)
    if mutate_host:
        mutate_host(host.served, r)
    if mutate_row:
        mutate_row(row)
    rc, said, path, sha = test.run_chunk(host, [row])
    test.assertEqual(rc, 0, said)
    test.assertEqual(os.listdir(os.path.join(test.out, 'records')), [])
    test.assertEqual(test.verify(sha, path)[0], 0)
    return test.codes()[0]


def run_key(r):
    return 'repos/%s/actions/runs/%d/attempts/%d' % (REPO, r['run_id'], r['run_attempt'])


class Refusals(Case):
    def test_run_not_that_attempt(self):
        self.assertEqual(refused(self, lambda s, r: s[run_key(r)].update(run_attempt=2)), 'RUN_NOT_THAT_ATTEMPT')

    def test_run_not_authoritative(self):
        self.assertEqual(refused(self, lambda s, r: s[run_key(r)].update(path='.github/workflows/advisory.yml')),
                         'RUN_NOT_AUTHORITATIVE')

    def test_run_not_dispatch(self):
        self.assertEqual(refused(self, lambda s, r: s[run_key(r)].update(event='push')), 'RUN_NOT_DISPATCH')

    def test_run_not_default_branch(self):
        self.assertEqual(refused(self, lambda s, r: s[run_key(r)].update(head_branch='side')), 'RUN_NOT_DEFAULT_BRANCH')

    def test_run_not_success(self):
        self.assertEqual(refused(self, lambda s, r: s[run_key(r)].update(conclusion='failure')), 'RUN_NOT_SUCCESS')

    def test_head_not_on_default(self):
        def m(s, r):
            s['repos/%s/compare/main...%s' % (REPO, r['run_head_sha'])] = {'status': 'ahead', 'ahead_by': 1}
        self.assertEqual(refused(self, m), 'PRODUCER_HEAD_NOT_ON_DEFAULT')

    def test_no_successful_check_and_read_job(self):
        def m(s, r):
            s[run_key(r) + '/jobs']['jobs'][1]['conclusion'] = 'failure'
        self.assertEqual(refused(self, m), 'NO_SUCCESSFUL_JOBS')

    def test_jobs_of_another_attempt(self):
        def m(s, r):
            s[run_key(r) + '/jobs']['jobs'][0]['run_attempt'] = 2
        self.assertEqual(refused(self, m), 'JOBS_FOREIGN')

    def test_no_attempt_whose_receipt_names_the_roster_head(self):
        self.assertEqual(refused(self, mutate_row=lambda row: row.update(head='0' * 40)), 'NO_MATCHING_ATTEMPT')

    def test_no_attempt_whose_receipt_names_the_pr(self):
        self.assertEqual(refused(self, mutate_row=lambda row: row.update(pr=row['pr'] + 1)), 'NO_MATCHING_ATTEMPT')

    def test_reader_decision_not_cleared(self):
        def line(r):
            p = copy.deepcopy(r['payload'])
            p['classes'], p['decision'] = ['unlisted'], 'UNION'
            return ['READ-RECEIPT ' + form.canon(p)]
        self.assertEqual(refused(self, receipt_lines=line), 'RECORD:reader')

    def test_k_is_not_the_roster_k(self):
        self.assertEqual(refused(self, mutate_row=lambda row: row.update(
            path='lean/PEqualNP/Outside/V_meta_70768__k8.lean')), 'RECORD:path')

    def test_surplus_row_on_a_value_record(self):
        self.assertEqual(refused(self, mutate_row=lambda row: row.update(
            kind='surplus', path='lean/PEqualNP/Outside/L_meta_70768.lean')), 'RECORD:path')

    def test_unit_is_not_the_roster_unit(self):
        self.assertEqual(refused(self, mutate_row=lambda row: row.update(unit='L-meta-1')), 'RECORD:gap')

    def test_two_receipt_lines(self):
        line = lambda r: ['READ-RECEIPT ' + form.canon(r['payload'])] * 2
        self.assertEqual(refused(self, receipt_lines=line), 'RECEIPT_NOT_ONE')

    def test_receipt_with_a_planted_field(self):
        """A receipt carrying a key outside the read-receipt form (here holding MARKER) is refused, and its record
        never leaves the stage."""
        def line(r):
            p = copy.deepcopy(r['payload'])
            p['note'] = MARKER
            return ['READ-RECEIPT ' + form.canon(p)]
        self.assertEqual(refused(self, receipt_lines=line), 'RECORD:payload.keys')

    def test_receipt_class_word_carrying_text(self):
        def line(r):
            p = copy.deepcopy(r['payload'])
            p['classes'], p['decision'] = [MARKER], 'UNION'
            p['authorized'] = p['authorized'] + [MARKER]
            return ['READ-RECEIPT ' + form.canon(p)]
        self.assertEqual(refused(self, receipt_lines=line), 'RECORD:payload.authorized')

    def test_host_error_on_the_log(self):
        """The API's job-logs hop answers 404: the row is typed with its step and status, and the ledger verifies."""
        self.assertEqual(refused(self, lambda s, r: s.pop('repos/%s/actions/jobs/%d/logs' % (REPO, r['read_job_id']))),
                         'HOST_ERROR:log.404')

    def test_rate_limit_stops_the_rest_of_the_chunk(self):
        a, b = fixture(0), fixture(1)
        host = Host().add(a).add(b)
        host.fail['repos/%s/actions/runs/%d' % (REPO, a['run_id'])] = b'gh: API rate limit exceeded (HTTP 403)'
        rc, said, path, sha = self.run_chunk(host, [row_of(a), row_of(b)])
        self.assertEqual(self.codes(), ['HOST_STOPPED', 'HOST_STOPPED'])
        self.assertEqual(self.verify(sha, path)[0], 0)


def log_key(r):
    return 'repos/%s/actions/jobs/%d/logs' % (REPO, r['read_job_id'])


def logs_requested(host):
    return [p for p in host.calls if p.endswith('/logs')]


class Derivation(Case):
    def test_binds_the_current_attempt_and_reads_no_earlier_log(self):
        """Attempt 1 has a failed read job, attempt 2 a receipt for another head, attempt 3 (the run's current attempt)
        the accepted one: attempt 3 is bound and no earlier attempt's log is ever requested."""
        base = fixture(0)
        a1, a2, a3 = attempt_of(base, 1), attempt_of(base, 2, head='a' * 40), attempt_of(base, 3)
        host = Host().add(a1).add(a2).add(a3)
        host.served[run_key(a1) + '/jobs']['jobs'][1]['conclusion'] = 'failure'
        rc, said, path, sha = self.run_chunk(host, [row_of(base)])
        self.assertEqual(self.codes(), ['ok'], said)
        ln = self.ledger()[1][0]
        self.assertEqual({f: ln[f] for f in ('attempt', 'check_job', 'read_job')}, derived_of(a3))
        rec = json.loads(open(os.path.join(self.out, 'records', ln['name']), 'rb').read())
        self.assertEqual((rec['run_attempt'], rec['check_job_id'], rec['read_job_id']), (3, a3['check_job_id'], a3['read_job_id']))
        self.assertEqual(logs_requested(host), [log_key(a3)])
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_two_attempts_name_the_same_pr_and_head_binds_the_current(self):
        """No uniqueness by silence: only the current attempt is a candidate, so an earlier attempt naming the same pr
        and head is neither read nor counted."""
        base = fixture(0)
        a1, a2 = attempt_of(base, 1), attempt_of(base, 2)
        host = Host().add(a1).add(a2)
        rc, said, path, sha = self.run_chunk(host, [row_of(base)])
        self.assertEqual(self.codes(), ['ok'], said)
        self.assertEqual(self.ledger()[1][0]['attempt'], 2)
        self.assertEqual(logs_requested(host), [log_key(a2)])
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_no_attempt_with_a_successful_check_and_read(self):
        base = fixture(0)
        a1, a2 = attempt_of(base, 1), attempt_of(base, 2)
        host = Host().add(a1).add(a2)
        host.served[run_key(a1) + '/jobs']['jobs'][0]['conclusion'] = 'failure'
        host.served[run_key(a2) + '/jobs']['jobs'][1]['conclusion'] = 'cancelled'
        self.run_chunk(host, [row_of(base)])
        self.assertEqual(self.codes(), ['NO_SUCCESSFUL_JOBS'])

    def test_ledger_ids_must_be_the_records(self):
        """The verifier binds the derived ids: a ledger line naming another attempt is refused."""
        base = fixture(0)
        rc, said, path, sha = self.run_chunk(Host().add(base), [row_of(base)])
        self.assertEqual(self.verify(sha, path)[0], 0)
        name = [n for n in os.listdir(self.out) if n.startswith('REEMIT-ROWS.')][0]
        fp = os.path.join(self.out, name)
        os.chmod(fp, 0o644)
        lines = open(fp, encoding='utf-8').read().splitlines()
        row = json.loads(lines[1])
        row['workflow'] = 'd16d88e73f763a7c9717f59c50f36236cd818c10'
        lines[1] = form.canon(row)
        open(fp, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
        self.assertEqual(self.verify(sha, path), (2, 'REFUSED: a record fails the v6 form on workflow_blob'))


class Authority(Case):
    """og-checker 3183e8829281: hosted authority before any receipt access, and the current eligible attempt bound."""

    def test_non_hosted_current_attempt_gets_no_log_fetched(self):
        for which in (0, 1):     # the check job, then the read job, on the shadow pool
            r = surplus_record()
            out = tempfile.mkdtemp(dir=self.tmp)
            host = Host().add(r)
            host.served[jobs_key(r)]['jobs'][which].update(labels=['pnp-gcp'], runner_group_id=6,
                                                           runner_group_name='pnp-gcp', runner_name='pnp-gcp-1')
            self.run_chunk(host, [row_of(r)], out=out)
            self.assertEqual([ln['code'] for ln in self.ledger(out)[1]], ['RUNNER_NOT_AUTHORITATIVE'], which)
            self.assertEqual(logs_requested(host), [], which)

    def test_non_hosted_extra_job_gets_no_log_fetched(self):
        """Every job of the attempt, not only the check and read jobs."""
        r = surplus_record()
        host = Host().add(r)
        extra = dict(host.served[jobs_key(r)]['jobs'][0], id=r['read_job_id'] + 1, name='extra', labels=['self-hosted'],
                     runner_group_id=1, runner_group_name='Default', runner_name='mac-1')
        host.served[jobs_key(r)]['jobs'].append(extra)
        self.run_chunk(host, [row_of(r)])
        self.assertEqual(self.codes(), ['RUNNER_NOT_AUTHORITATIVE'])
        self.assertEqual(logs_requested(host), [])

    def test_non_pilot_workflow_object_gets_no_log_fetched(self):
        for blob in ('0123456789abcdef0123456789abcdef01234567', '45d8ad449ee9af2c870b0c8074b46740e5bb8d1c'):
            r = surplus_record(blob=blob)
            out = tempfile.mkdtemp(dir=self.tmp)
            host = Host().add(r)
            self.run_chunk(host, [row_of(r)], out=out)
            self.assertEqual([ln['code'] for ln in self.ledger(out)[1]], ['WORKFLOW_NOT_PILOT'], blob)
            self.assertEqual(logs_requested(host), [], blob)

    def test_failed_current_attempt_gets_no_log_fetched(self):
        r = fixture(0)
        host = Host().add(r)
        host.served[run_key(r)]['conclusion'] = 'failure'
        self.run_chunk(host, [row_of(r)])
        self.assertEqual(self.codes(), ['RUN_NOT_SUCCESS'])
        self.assertEqual(logs_requested(host), [])

    def test_match_only_at_an_earlier_attempt_refuses(self):
        """Attempt 1's receipt names this pr and head; the current attempt 2 is eligible but its receipt names another
        head. The row parks, and attempt 1's log is never requested."""
        base = fixture(0)
        a1, a2 = attempt_of(base, 1), attempt_of(base, 2, head='a' * 40)
        host = Host().add(a1).add(a2)
        rc, said, path, sha = self.run_chunk(host, [row_of(base)])
        self.assertEqual(self.codes(), ['NO_MATCHING_ATTEMPT'])
        self.assertEqual(logs_requested(host), [log_key(a2)])
        self.assertEqual(os.listdir(os.path.join(self.out, 'records')), [])
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_ineligible_current_attempt_refuses_despite_an_earlier_match(self):
        base = fixture(0)
        a1, a2 = attempt_of(base, 1), attempt_of(base, 2)
        host = Host().add(a1).add(a2)
        host.served[run_key(a2) + '/jobs']['jobs'][1]['conclusion'] = 'failure'
        self.run_chunk(host, [row_of(base)])
        self.assertEqual(self.codes(), ['NO_SUCCESSFUL_JOBS'])
        self.assertEqual(logs_requested(host), [])

    def test_unreadable_current_attempt_log_refuses(self):
        """Attempt 1 matches; the current attempt 2's log carries no receipt, or one that does not parse: refused,
        never one match among several candidates."""
        base = fixture(0)
        for lines in ([], ['READ-RECEIPT {not json']):
            a1, a2 = attempt_of(base, 1), attempt_of(base, 2)
            out = tempfile.mkdtemp(dir=self.tmp)
            host = Host().add(a1).add(a2, receipt_lines=lines)
            self.run_chunk(host, [row_of(base)], out=out)
            self.assertEqual([ln.get('code', 'ok') for ln in self.ledger(out)[1]], ['RECEIPT_NOT_ONE'], lines)
            self.assertEqual(os.listdir(os.path.join(out, 'records')), [])

    def test_run_whose_attempt_moves_mid_row_refuses(self):
        r = fixture(0)
        host = Host().add(r)
        served, http = host.served, host.http
        top = 'repos/%s/actions/runs/%d' % (REPO, r['run_id'])

        def moving(url, auth):
            out = http(url, auth)
            if url.endswith('/logs'):
                served[top] = dict(served[top], run_attempt=r['run_attempt'] + 1)
            return out
        host.http = moving
        self.run_chunk(host, [row_of(r)])
        self.assertEqual(self.codes(), ['RUN_ATTEMPT_MOVED'])
        self.assertEqual(os.listdir(os.path.join(self.out, 'records')), [])

    def test_happy_path_unchanged_and_authority_first(self):
        """The record and ledger line as before, and the host sees the run, the attempt, the workflow object and the job
        list before the one log, then the run again."""
        r = fixture(0)
        host = Host().add(r)
        rc, said, path, sha = self.run_chunk(host, [row_of(r)])
        self.assertEqual(self.codes(), ['ok'], said)
        ln = self.ledger()[1][0]
        self.assertEqual({f: ln[f] for f in ('attempt', 'check_job', 'read_job', 'workflow')},
                         dict(derived_of(r), workflow=LIVE))
        self.assertEqual([j['runner_group_name'] for j in ln['jobs']], ['GitHub Actions', 'GitHub Actions'])
        got = json.loads(open(os.path.join(self.out, 'records', ln['name']), 'rb').read())
        want = original(0)
        for f in ('log_sha256', 'producer', 'produced_at', 'workflow_blob'):
            got.pop(f), want.pop(f)
        self.assertEqual(got, want)
        top = 'repos/%s/actions/runs/%d' % (REPO, r['run_id'])
        self.assertEqual(host.calls[:6], [top, run_key(r), 'repos/%s/contents/%s?ref=%s' % (REPO, form.WORKFLOW, r['run_head_sha']),
                                          jobs_key(r), log_key(r), top])
        self.assertEqual(logs_requested(host), [log_key(r)])
        self.assertEqual(self.verify(sha, path)[0], 0)


class HostErrors(Case):
    """A host error names its step and status class; only the three digits of gh's error text are ever read."""

    def test_each_step_typed(self):
        for step, key in (('run', lambda r: 'repos/%s/actions/runs/%d' % (REPO, r['run_id'])),
                          ('attempt', run_key), ('jobs', jobs_key),
                          ('contents', lambda r: 'repos/%s/contents/%s?ref=%s' % (REPO, form.WORKFLOW, r['run_head_sha']))):
            out = tempfile.mkdtemp(dir=self.tmp)
            r = fixture(0)
            host = Host().add(r)
            host.fail[key(r)] = b'gh: Not Found (HTTP 404)'
            self.run_chunk(host, [row_of(r)], out=out)
            self.assertEqual([ln.get('code', 'ok') for ln in self.ledger(out)[1]], ['HOST_ERROR:%s.404' % step], step)

    def test_gh_error_text_never_leaks(self):
        """Only the digits of 'HTTP <nnn>' are read; a line without them, or with a longer number, is 'none'. The
        MARKER in the error text reaches no output file and no printed line (tearDown)."""
        for err, want in ((b'gh: ' + MARKER.encode() + b' upstream (HTTP 502)\n' + MARKER.encode(), 'HOST_ERROR:jobs.502'),
                          (MARKER.encode() + b' no status line', 'HOST_ERROR:jobs.none'),
                          (b'(HTTP 5021) ' + MARKER.encode(), 'HOST_ERROR:jobs.none'),
                          (b'', 'HOST_ERROR:jobs.none')):
            out = tempfile.mkdtemp(dir=self.tmp)
            r = fixture(0)
            host = Host().add(r)
            host.fail[jobs_key(r)] = err
            self.run_chunk(host, [row_of(r)], out=out)
            lines = self.ledger(out)[1]
            self.assertEqual([ln.get('code', 'ok') for ln in lines], [want], want)
            self.assertNotIn(MARKER, json.dumps(lines))
            self.assertEqual(self.verify(hashlib.sha256(open(os.path.join(self.tmp, 'roster.jsonl'), 'rb').read()).hexdigest(),
                                         os.path.join(self.tmp, 'roster.jsonl'), out=out)[0], 0)


class LogRedirect(Case):
    """The job log in two explicit hops: the API's redirect is read, never followed, and the signed blob URL is fetched
    with no token (the fake blob answers 401 to the token, as the real one was measured to)."""

    def test_each_redirect_status_reaches_the_log_without_the_token(self):
        for status in (302, 303, 307):
            out = tempfile.mkdtemp(dir=self.tmp)
            r = fixture(0)
            host = Host().add(r)
            host.redirect = status
            rc, said, path, sha = self.run_chunk(host, [row_of(r)], out=out)
            self.assertEqual([ln.get('code', 'ok') for ln in self.ledger(out)[1]], ['ok'], status)
            self.assertEqual(len(host.blob_calls), 1, status)
            self.assertEqual(self.verify(sha, path, out=out)[0], 0)

    def code_with(self, setup):
        r = fixture(0)
        host = Host().add(r)
        setup(host)
        self.run_chunk(host, [row_of(r)])
        self.assertEqual(os.listdir(os.path.join(self.out, 'records')), [])
        return self.codes()[0], host

    def test_redirect_without_location(self):
        def setup(h):
            h.location = lambda path: ''
        code, host = self.code_with(setup)
        self.assertEqual((code, host.blob_calls), ('HOST_ERROR:log.nolocation', []))

    def test_location_not_https_or_not_a_blob_host_is_never_fetched(self):
        for loc in ('http://productionresultssa14.blob.core.windows.net/x?sig=1',
                    'https://example.com/x?sig=1',
                    'https://productionresultssa14.blob.core.windows.net.example.com/x',
                    'https://user@productionresultssa14.blob.core.windows.net/x',
                    'https://productionresultssa14.blob.core.windows.net:8443/x',
                    'https://api.github.com/repos/x/logs',
                    '/relative/path'):
            out = tempfile.mkdtemp(dir=self.tmp)
            r = fixture(0)
            host = Host().add(r)
            host.location = lambda path, loc=loc: loc
            self.run_chunk(host, [row_of(r)], out=out)
            self.assertEqual([ln.get('code', 'ok') for ln in self.ledger(out)[1]], ['HOST_ERROR:log.badlocation'], loc)
            self.assertEqual(host.blob_calls, [], loc)

    def test_blob_401(self):
        def setup(h):
            h.blob_status = 401
        self.assertEqual(self.code_with(setup)[0], 'HOST_ERROR:blob.401')

    def test_api_hop_other_status(self):
        def setup(h):
            h.redirect = 500
        code, host = self.code_with(setup)
        self.assertEqual((code, host.blob_calls), ('HOST_ERROR:log.500', []))

    def test_api_hop_rate_limit_stops_the_chunk(self):
        def setup(h):
            h.redirect = 429
        self.assertEqual(self.code_with(setup)[0], 'HOST_STOPPED')


class Roster(Case):
    def test_digest_refused_and_nothing_written(self):
        r = fixture(0)
        path, sha = self.roster([row_of(r)])
        said = []
        rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', 'f' * 64, '--rows', '1', '--chunk-size', '20',
                          '--chunk-index', '0', '--producer', PRODUCER, '--out', self.out, '--stage', self.stage],
                         out=said.append, gate=reemit.RunGate(call=Host().add(r).call))
        self.assertEqual((rc, said), (2, ['REFUSED: ROSTER_DIGEST']))
        self.assertEqual(os.listdir(self.out), [])

    def test_repeat_and_noncanonical_rosters_refused(self):
        r = row_of(fixture(0))
        for rows, data in (([r, r], None), (None, (json.dumps(r) + '\n').encode())):
            if data is None:
                path, sha = self.roster(rows)
            else:
                path = os.path.join(self.tmp, 'raw.jsonl')
                open(path, 'wb').write(data)
                sha = hashlib.sha256(data).hexdigest()
            with self.assertRaises(reemit.Refused):
                reemit.load_roster(path, sha, len(rows or [r]))

    def test_producer_object_pinned(self):
        r = fixture(0)
        path, sha = self.roster([row_of(r)])
        said = []
        rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', sha, '--rows', '1', '--chunk-size', '20', '--chunk-index',
                          '0', '--producer', '0' * 40, '--out', self.out, '--stage', self.stage], out=said.append)
        self.assertEqual((rc, said), (2, ['REFUSED: PRODUCER_OBJECT']))

    def test_chunks_are_disjoint_and_cover_the_roster(self):
        recs = [fixture(0), fixture(1), surplus_record()]
        host = Host()
        for r in recs:
            host.add(r)
        rows = [row_of(r) for r in recs]
        seen = []
        for index in (0, 1):
            out = os.path.join(self.tmp, 'out%d' % index)
            os.mkdir(out)
            rc, said, path, sha = self.run_chunk(host, rows, size=2, index=index, out=out)
            self.assertEqual(rc, 0, said)
            seen += [ln['i'] for ln in self.ledger(out)[1]]
            self.assertEqual(self.verify(sha, path, out=out)[0], 0)
        self.assertEqual(seen, [0, 1, 2])
        self.assertEqual(self.run_chunk(host, rows, size=2, index=2)[0], 2)


class Verifier(Case):
    def good(self):
        r = fixture(0)
        rc, said, path, sha = self.run_chunk(Host().add(r), [row_of(r)])
        self.assertEqual(rc, 0, said)
        return path, sha

    def test_extra_file_refused(self):
        path, sha = self.good()
        open(os.path.join(self.out, 'job.log'), 'w').write('x')
        self.assertEqual(self.verify(sha, path)[0], 2)

    def test_tampered_record_refused(self):
        path, sha = self.good()
        rec = os.path.join(self.out, 'records', os.listdir(os.path.join(self.out, 'records'))[0])
        os.chmod(rec, 0o644)
        data = open(rec, 'rb').read().replace(b'"PLAIN"', b'"UNION"')
        open(rec, 'wb').write(data)
        self.assertEqual(self.verify(sha, path)[0], 2)

    def test_other_roster_and_other_producer_refused(self):
        path, sha = self.good()
        self.assertEqual(self.verify('e' * 64, path)[0], 2)
        self.assertEqual(self.verify(sha, path, producer='1' * 40)[0], 2)
        other, osha = self.roster([row_of(fixture(1))], name='other.jsonl')
        self.assertEqual(self.verify(osha, other)[0], 2)

    def test_roster_and_named_run_required(self):
        path, sha = self.good()
        said = []
        self.assertEqual(verifier.main(['v', '--dir', self.out, '--roster-sha256', sha, '--producer', PRODUCER,
                                        '--run-id', RUN_ID, '--run-attempt', RUN_ATTEMPT], out=said.append), 2)
        self.assertEqual(verifier.main(['v', '--dir', self.out, '--roster', path, '--roster-sha256', sha, '--producer',
                                        PRODUCER], out=said.append), 2)
        self.assertEqual(self.verify(sha, path, run_id='9000000002'), (2, 'REFUSED: the ledger is not of the named run'))
        self.assertEqual(self.verify(sha, path, run_attempt='2'), (2, 'REFUSED: the ledger is not of the named run'))
        self.assertEqual(self.verify(sha, path)[0], 0)

    def test_hosted_job_group_receipt_required(self):
        """A ledger line whose job-group receipt is edited to a shadow group is refused."""
        path, sha = self.good()
        name = [n for n in os.listdir(self.out) if n.startswith('REEMIT-ROWS.')][0]
        fp = os.path.join(self.out, name)
        os.chmod(fp, 0o644)
        lines = open(fp, encoding='utf-8').read().splitlines()
        row = json.loads(lines[1])
        row['jobs'][0].update(runner_group_id=6, runner_group_name='pnp-gcp')
        lines[1] = form.canon(row)
        open(fp, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
        self.assertEqual(self.verify(sha, path),
                         (2, 'REFUSED: an ok ledger line has no hosted job-group receipt for its check and read jobs'))


def jobs_key(r):
    return 'repos/%s/actions/runs/%d/attempts/%d/jobs' % (REPO, r['run_id'], r['run_attempt'])


class Gate(Case):
    def test_each_pilot_object_accepted_only_on_the_hosted_group(self):
        for blob in PILOT:
            r = surplus_record(blob=blob)
            out = tempfile.mkdtemp(dir=self.tmp)
            rc, said, path, sha = self.run_chunk(Host().add(r), [row_of(r)], out=out)
            head, lines = self.ledger(out)
            self.assertEqual([ln.get('code', 'ok') for ln in lines], ['ok'], blob)
            self.assertEqual((lines[0]['workflow'], [j['runner_group_name'] for j in lines[0]['jobs']]),
                             (blob, ['GitHub Actions', 'GitHub Actions']))
            self.assertEqual(self.verify(sha, path, out=out)[0], 0)
            for which in (0, 1):     # the check job, then the read job, on the shadow pool
                out = tempfile.mkdtemp(dir=self.tmp)
                host = Host().add(r)
                host.served[jobs_key(r)]['jobs'][which].update(labels=['pnp-gcp'], runner_group_id=6,
                                                               runner_group_name='pnp-gcp', runner_name='pnp-gcp-1')
                self.run_chunk(host, [row_of(r)], out=out)
                self.assertEqual([ln['code'] for ln in self.ledger(out)[1]], ['RUNNER_NOT_AUTHORITATIVE'], (blob, which))

    def test_shadow_self_hosted_and_foreign_runners_refused(self):
        cases = (
            {'labels': ['pnp-gcp']},                                              # the shadow pool by label
            {'runner_group_id': 6, 'runner_group_name': 'pnp-gcp'},              # the shadow group
            {'runner_group_id': 1, 'runner_group_name': 'Default', 'labels': ['self-hosted'], 'runner_name': 'mac-1'},
            {'runner_group_id': 5, 'runner_group_name': 'pnp-hosted', 'labels': ['pnp-8core'], 'runner_name': 'pnp-8core-1'},
            {'runner_name': 'my-runner'},                                         # not of the hosted name form
            {'labels': ['ubuntu-24.04', 'self-hosted']},
            {'runner_group_id': False},
        )
        for change in cases:
            r = surplus_record()
            out = tempfile.mkdtemp(dir=self.tmp)
            host = Host().add(r)
            host.served[jobs_key(r)]['jobs'][1].update(change)
            self.run_chunk(host, [row_of(r)], out=out)
            self.assertEqual([ln['code'] for ln in self.ledger(out)[1]], ['RUNNER_NOT_AUTHORITATIVE'], change)
            self.assertEqual(os.listdir(os.path.join(out, 'records')), [])


class Pilot(Case):
    """The committed pilot: the roster file, the workflow's pins and its refusal of any other roster."""
    ROOT = os.path.dirname(os.path.dirname(HERE))
    ROSTER = os.path.join(ROOT, 'reemit', 'pilot-roster.jsonl')
    WORKFLOW = os.path.join(ROOT, '.github', 'workflows', 'reemit-v6.yml')

    def pin(self, name):
        for ln in open(self.WORKFLOW, encoding='utf-8'):
            if ln.strip().startswith(name + ':'):
                return ln.split(':', 1)[1].strip().strip("'")
        return None

    def test_workflow_pins_the_roster_and_the_producer(self):
        raw = open(self.ROSTER, 'rb').read()
        self.assertEqual(self.pin('PILOT_ROSTER_SHA256'), hashlib.sha256(raw).hexdigest())
        self.assertEqual(self.pin('PILOT_ROWS'), '20')
        self.assertEqual(self.pin('PRODUCER_BLOB'), PRODUCER)
        self.assertEqual(len(reemit.load_roster(self.ROSTER, hashlib.sha256(raw).hexdigest(), 20)), 20)
        text = open(self.WORKFLOW, encoding='utf-8').read()
        self.assertIn('\non:\n  workflow_dispatch:\n\n', text)
        self.assertNotIn('\n    inputs:', text)

    def test_any_other_roster_refused(self):
        raw = open(self.ROSTER, 'rb').read()
        sha = hashlib.sha256(raw).hexdigest()
        with self.assertRaises(reemit.Refused) as e:
            reemit.load_roster(self.ROSTER, sha, 19)
        self.assertEqual(str(e.exception), 'ROSTER_ROWS')
        short = os.path.join(self.tmp, 'nineteen.jsonl')
        open(short, 'wb').write(b''.join(raw.splitlines(True)[:19]))
        for path, want in ((short, 'ROSTER_DIGEST'),):
            with self.assertRaises(reemit.Refused) as e:
                reemit.load_roster(path, sha, 20)
            self.assertEqual(str(e.exception), want)



def synthetic_rows(n):
    """n roster rows of the six-key form, each its own pr and run (not served: each parks as a host error)."""
    base = row_of(fixture(0))
    return [dict(base, pr=100000 + k, run=48000000000 + k) for k in range(n)]


class Chunks(Case):
    """The full-roster dispatch runs ONE chunk: rows [i * size, i * size + size), named by roster and chunk."""

    def test_each_chunk_is_exactly_its_slice_and_names_itself(self):
        rows = synthetic_rows(7)
        for index in (0, 1, 2):
            out = os.path.join(self.tmp, 'out%d' % index)
            os.mkdir(out)
            rc, said, path, sha = self.run_chunk(Host(), rows, size=3, index=index, out=out)
            self.assertEqual(rc, 0, said)
            head, lines = self.ledger(out)
            want = rows[index * 3:index * 3 + 3]
            self.assertEqual([(ln['i'], ln['pr'], ln['run']) for ln in lines],
                             [(index * 3 + k, r['pr'], r['run']) for k, r in enumerate(want)])
            self.assertEqual((head['first'], head['count'], head['chunk_index'], head['chunk_size']),
                             (index * 3, len(want), index, 3))
            self.assertEqual([n for n in os.listdir(out) if n.startswith('REEMIT-ROWS.')],
                             ['REEMIT-ROWS.%s.3.%d.jsonl' % (sha[:12], index)])
            self.assertEqual(self.verify(sha, path, out=out)[0], 0)

    def test_chunk_index_out_of_range_or_not_a_number_refused(self):
        rows = synthetic_rows(7)
        self.assertEqual(self.run_chunk(Host(), rows, size=3, index=3)[:2], (2, ['REFUSED: CHUNK_OUT_OF_RANGE']))
        path, sha = self.roster(rows)
        for bad in ('-1', 'x', '1.5', '01', '1e2', ''):
            said = []
            rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', sha, '--rows', '7', '--chunk-size', '3',
                              '--chunk-index', bad, '--producer', PRODUCER, '--out', self.out, '--stage', self.stage],
                             out=said.append, gate=reemit.RunGate(call=Host().call))
            self.assertEqual((rc, said), (2, ['REFUSED: CHUNK_FORM']), bad)
        self.assertEqual(os.listdir(self.out), [])

    def test_api_calls_per_row(self):
        """THE RATE CEILING, counted on the code path with the real API's shape (the run's repository object carries no
        default_branch): 5 API calls a row (run, attempt, jobs, the log's API hop, run again) plus 2 per distinct run
        head (workflow file, compare) plus 1 per chunk (repository); the blob hop is 1 more host call a row, not an
        API call."""
        recs = [fixture(0), fixture(1), surplus_record()]
        host = Host()
        for r in recs:
            host.add(r)
        for k, v in host.served.items():
            if isinstance(v, dict) and isinstance(v.get('repository'), dict):
                v['repository'].pop('default_branch', None)
        host.served['repos/' + REPO] = {'full_name': REPO, 'default_branch': 'main'}
        rc, said, path, sha = self.run_chunk(host, [row_of(r) for r in recs])
        self.assertEqual(self.codes(), ['ok', 'ok', 'ok'], said)
        n, heads = len(recs), len({r['run_head_sha'] for r in recs})
        self.assertEqual((n, heads), (3, 2))
        self.assertEqual(len(host.calls), 5 * n + 2 * heads + 1)
        self.assertEqual(len(host.blob_calls), n)
        self.assertEqual(self.ledger()[0]['host_calls'], 6 * n + 2 * heads + 1)
        per_row = [p for p in host.calls if p != 'repos/' + REPO and '/compare/' not in p and '/contents/' not in p]
        self.assertEqual(len(per_row), 5 * n)
        self.assertEqual(self.verify(sha, path)[0], 0)


class RosterWorkflow(Case):
    """The full-roster dispatch workflow: one typed input refused in the first step, the pins, the budget."""
    ROOT = os.path.dirname(os.path.dirname(HERE))
    WORKFLOW = os.path.join(ROOT, '.github', 'workflows', 'reemit-v6-roster.yml')
    PILOT = os.path.join(ROOT, '.github', 'workflows', 'reemit-v6.yml')
    ROSTER = os.path.join(ROOT, 'reemit', 'roster.jsonl')

    def text(self):
        return open(self.WORKFLOW, encoding='utf-8').read()

    def pin(self, name, path=None):
        for ln in open(path or self.WORKFLOW, encoding='utf-8'):
            if ln.strip().startswith(name + ':'):
                return ln.split(':', 1)[1].strip().strip("'")
        return None

    def first_step(self):
        lines = self.text().split('\n')
        at = next(i for i, ln in enumerate(lines) if ln.strip().startswith('- name: ')) + 1
        run = next(i for i in range(at, len(lines)) if lines[i].strip() == 'run: |')
        indent = len(lines[run]) - len(lines[run].lstrip())
        body = []
        for ln in lines[run + 1:]:
            if ln.strip() and len(ln) - len(ln.lstrip()) <= indent:
                break
            body.append(ln)
        return textwrap.dedent('\n'.join(body))

    def step(self, index, rows='2688', size='60', sha='a' * 64):
        outf = os.path.join(self.tmp, 'gh_output')
        open(outf, 'w').close()
        env = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'GITHUB_REF': 'refs/heads/main', 'DEFAULT_BRANCH': 'main',
               'ROSTER_SHA256': sha, 'ROSTER_ROWS': rows, 'CHUNK_SIZE': size, 'CHUNK_INDEX': index, 'GITHUB_OUTPUT': outf}
        p = subprocess.run(['bash', '-c', self.first_step()], env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=30)
        return p.returncode, p.stdout.decode(), open(outf).read()

    def test_first_step_takes_only_a_chunk_of_the_roster(self):
        self.assertTrue(self.text().split('steps:')[1].lstrip().startswith(
            '- name: Refuse a run from another branch, and any chunk index outside the roster'))
        for index in ('0', '44'):
            rc, out, got = self.step(index)
            self.assertEqual((rc, got), (0, 'index=%s\nroster12=%s\n' % (index, 'a' * 12)), index)
        for index in ('45', '100', '-1', '1.5', '01', '1e2', 'abc', '', ' 1', '1 ', '3;true', '0x1'):
            rc, out, got = self.step(index)
            self.assertEqual((rc, got), (1, ''), repr(index))
            self.assertIn(out, ('REFUSED: chunk_index is not a whole number\n', 'REFUSED: chunk_index is outside the roster\n'),
                          repr(index))      # our words only: the input is never echoed

    def test_placeholder_pin_refuses_every_chunk(self):
        sha, rows = self.pin('ROSTER_SHA256'), self.pin('ROSTER_ROWS')
        if sha == '0' * 64:
            self.assertEqual(rows, '0')
            self.assertFalse(os.path.exists(self.ROSTER))
            rc, out, got = self.step('0', rows=rows, sha=sha)
            self.assertEqual((rc, out.strip(), got), (1, 'REFUSED: the roster pin is not set', ''))
        else:      # the roster commit: the pin is the file's digest and its row count
            raw = open(self.ROSTER, 'rb').read()
            self.assertEqual(sha, hashlib.sha256(raw).hexdigest())
            self.assertEqual(len(reemit.load_roster(self.ROSTER, sha, int(rows))), int(rows))

    def test_pins_budget_and_one_at_a_time(self):
        size = int(self.pin('CHUNK_SIZE'))
        self.assertTrue(1 <= size <= reemit.MAX_CHUNK)
        budget = int(self.pin('CHUNK_API_BUDGET'))
        self.assertEqual(budget, 7 * size + 1)
        self.assertLess(budget, 800)
        self.assertLessEqual(2 * budget, 850)      # two chunks an hour at their worst, with room for the repository
        self.assertEqual(self.pin('PRODUCER_BLOB'), PRODUCER)
        self.assertEqual(self.pin('PRODUCER_BLOB'), self.pin('PRODUCER_BLOB', self.PILOT))
        self.assertEqual(self.pin('BATCH_BLOB'), self.pin('BATCH_BLOB', self.PILOT))
        text = self.text()
        self.assertIn('\non:\n  workflow_dispatch:\n    inputs:\n      chunk_index:\n', text)
        inputs = text.split('    inputs:\n')[1].split('\npermissions:')[0]
        self.assertEqual([ln.strip() for ln in inputs.split('\n') if ln.startswith('      ') and not ln.startswith('       ')],
                         ['chunk_index:'])
        self.assertIn('\nconcurrency:\n  group: reemit-v6\n  cancel-in-progress: false\n', text)
        self.assertEqual(text.count('${{ inputs.chunk_index }}'), 1)      # read once, into the first step's env
        self.assertIn('REEMIT-ROWS.${ROSTER_SHA256:0:12}.$CHUNK_SIZE.$CHUNK_INDEX.jsonl', text)
        self.assertIn('name: reemit-v6-roster-${{ steps.chunk.outputs.roster12 }}-c${{ steps.chunk.outputs.index }}-'
                      '${{ github.run_id }}-${{ github.run_attempt }}', text)

if __name__ == '__main__':
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromModule(
        sys.modules[__name__]))
    text = stream.getvalue()
    assert MARKER not in text
    sys.stdout.write(text)
    sys.exit(0 if result.wasSuccessful() else 1)
