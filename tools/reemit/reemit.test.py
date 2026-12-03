"""tools/reemit/reemit_test.py: the re-emit and its verifier on fixtures only, NO network.

  python3 -I -B tools/reemit/reemit_test.py

The host is a dict of fixture answers built from the two real v6 records in tools/reemit/fixtures (the hub's own test
fixtures) plus synthetic surplus cases. Every log and host answer carries MARKER outside the receipt line; no output
file, no ledger and no printed line may ever contain it.
"""
import copy, hashlib, importlib.util, io, json, os, shutil, sys, tempfile, unittest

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


def fixture(i):
    with open(FIX[i], 'rb') as fh:
        return json.loads(fh.read())


def surplus_record(blob='ceef48b058087ed09062fa84d26bd57320e37b0c'):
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
    """The fixture host: path -> answer bytes; a path not served answers HTTP 404. Counts every call."""

    def __init__(self):
        self.served, self.fail = {}, {}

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
        job = lambda i, name, start, end: {'id': i, 'name': name, 'run_id': run, 'run_attempt': att, 'status': 'completed',
                                           'conclusion': 'success', 'started_at': start, 'completed_at': end,
                                           'steps': [{'name': MARKER}]}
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
        said = []
        rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', sha, '--chunk-size', str(size),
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

    def verify(self, sha, roster=None, out=None):
        said = []
        rc = verifier.main(['v', '--dir', out or self.out, '--roster-sha256', sha, '--producer', PRODUCER]
                           + (['--roster', roster] if roster else []), out=said.append)
        Case.printed += said
        return rc, said[0]


class Parser(Case):
    def test_real_fixtures_reproduce_their_records(self):
        """The two real v6 records re-emitted from their receipts: every field equal but the log digest (a fixture
        log), the producer object (today's landed producer) and the production time."""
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
            for f in ('log_sha256', 'producer', 'produced_at'):
                got.pop(f), r.pop(f)
            self.assertEqual(got, r)
        self.assertEqual(self.verify(sha, path)[0], 0)
        self.assertEqual(self.verify(sha)[0], 0)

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

    def test_workflow_object_outside_the_producer_set(self):
        """A run after the RD cutoff on an authoritative.yml object the producer does not list is still refused."""
        r = surplus_record(blob='0123456789abcdef0123456789abcdef01234567')
        self.run_chunk(Host().add(r), [row_of(r)])
        self.assertEqual(self.codes(), ['PRODUCER_WORKFLOW_OBJECT'])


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
        self.assertEqual(refused(self, lambda s, r: s.pop('repos/%s/actions/jobs/%d/logs' % (REPO, r['read_job_id']))),
                         'HOST_ERROR')

    def test_rate_limit_stops_the_rest_of_the_chunk(self):
        a, b = fixture(0), fixture(1)
        host = Host().add(a).add(b)
        host.fail['repos/%s/actions/runs/%d' % (REPO, a['run_id'])] = b'gh: API rate limit exceeded (HTTP 403)'
        rc, said, path, sha = self.run_chunk(host, [row_of(a), row_of(b)])
        self.assertEqual(self.codes(), ['HOST_STOPPED', 'HOST_STOPPED'])
        self.assertEqual(self.verify(sha, path)[0], 0)


class Derivation(Case):
    def test_picks_the_one_attempt_whose_receipt_names_pr_and_head(self):
        """Attempt 1 has a failed read job, attempt 2 a receipt for another head, attempt 3 the accepted one."""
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
        self.assertEqual(self.verify(sha, path)[0], 0)
        self.assertEqual(self.verify(sha)[0], 0)

    def test_two_attempts_name_the_same_pr_and_head(self):
        base = fixture(0)
        host = Host().add(attempt_of(base, 1)).add(attempt_of(base, 2))
        rc, said, path, sha = self.run_chunk(host, [row_of(base)])
        self.assertEqual(self.codes(), ['AMBIGUOUS_ATTEMPT'])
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
        row['check_job'] += 1
        lines[1] = form.canon(row)
        open(fp, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
        self.assertEqual(self.verify(sha, path), (2, 'REFUSED: a record fails the v6 form on check_job_id'))


class Roster(Case):
    def test_digest_refused_and_nothing_written(self):
        r = fixture(0)
        path, sha = self.roster([row_of(r)])
        said = []
        rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', 'f' * 64, '--chunk-size', '20',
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
                reemit.load_roster(path, sha)

    def test_producer_object_pinned(self):
        r = fixture(0)
        path, sha = self.roster([row_of(r)])
        said = []
        rc = reemit.main(['reemit.py', '--roster', path, '--roster-sha256', sha, '--chunk-size', '20', '--chunk-index',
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
        self.assertEqual(self.verify('e' * 64)[0], 2)
        said = []
        self.assertEqual(verifier.main(['v', '--dir', self.out, '--roster-sha256', sha, '--producer', '1' * 40],
                                       out=said.append), 2)


if __name__ == '__main__':
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromModule(
        sys.modules[__name__]))
    text = stream.getvalue()
    assert MARKER not in text
    sys.stdout.write(text)
    sys.exit(0 if result.wasSuccessful() else 1)
