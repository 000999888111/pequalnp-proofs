#!/usr/bin/env python3
"""Runner regressions on generated team data. Run with python3 -I tools/read-col0.test.py."""
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parent
DECISION = TOOLS / 'read-decision.py'
SHADOW = TOOLS / 'read-col0-shadow.py'
JUDGE = 'eb4c06d94767d08ae360d1747b706244f146b6b4'
STEM = 'L_balance_1'
NAME = 'PEqualNP.Outside.' + STEM
HEADER = f'theorem {NAME} (nₐ : Nat) : 0 - nₐ = 0 - nₐ :=\n'


def zero_tree(leaves):
    if leaves == 1:
        return '0'
    half = leaves // 2
    return '(' + zero_tree(half) + ' -\n    ' + zero_tree(leaves - half) + ')'


def generated(leaves=4):
    return HEADER + '  Eq.refl (\n    ' + zero_tree(leaves) + ' -\nnₐ\n  )\n'


def call(raw, version='rd-1', stem=STEM, attempt='2', run=41):
    with tempfile.TemporaryDirectory() as directory:
        proof = Path(directory) / 'proof.lean'
        proof.write_bytes(raw)
        args = [sys.executable, '-I', '-S', str(DECISION), str(proof), JUDGE]
        if version == 'rd-2':
            args.extend(['--rd-2', str(run), attempt, stem])
        proc = subprocess.run(args, capture_output=True, check=True, timeout=30)
    assert proc.stderr == b'' and proc.stdout.count(b'\n') == 1
    return json.loads(proc.stdout)


def state(record):
    return {k: record[k] for k in ('decision', 'classes', 'shapes', 'nshapes')}


class Clearance(unittest.TestCase):
    def test_generated_operand_changes_a_real_baseline_hold(self):
        raw = generated(2395).encode()
        baseline = call(raw)
        self.assertEqual(baseline['shapes'], [[2398, 'COL0', 'ident', 'sym']])
        self.assertEqual(baseline['decision'], 'HOLD')
        trial = call(raw, 'rd-2')
        self.assertEqual((trial['decision'], trial['classes']), ('UNION', ['structural-continuation']))
        self.assertEqual(trial['classifier'], 'rd-2')
        self.assertEqual(trial['baseline'], state(baseline))
        self.assertEqual(trial['binding'], ['41', '2', hashlib.sha256(raw).hexdigest(), hashlib.sha256(NAME.encode()).hexdigest()])

    def test_refusals(self):
        proof = generated()
        cases = {
            'second declaration': 'theorem side : True := True.intro\n' + proof,
            'command': 'universe u\n' + proof,
            'attribute': '@[simp] ' + proof,
            'attribute command': 'attribute [simp] Nat.add_zero\n' + proof,
            'macro': 'macro "unitCell" : term => `(0)\n' + proof,
            'notation': 'notation "unitCell" => (0 : Nat)\n' + proof,
            'open': 'open Nat\n' + proof,
            'set_option': 'set_option maxRecDepth 800 in\n' + proof,
            'doc comment': '/-- A finite difference. -/\n' + proof,
            'module doc': '/-! Differences. -/\n' + proof,
            'malformed term': proof.replace('0 -\n    0', '0 0', 1),
            'glued proof application': proof.replace('Eq.refl (', 'Eq.refl('),
            'layout ends application': proof.replace('Eq.refl (', 'Eq.refl\n('),
            'missing close': proof.rstrip()[:-1],
            'wrong close': proof.rstrip()[:-1] + ']',
            'trailing command': proof.rstrip() + ' open Nat\n',
            'unknown command': proof + 'suppress_compilation\n',
            'unconsumed byte': proof + ';',
            'outside delimiter': HEADER + '  -- a finite difference\n  Eq.refl 0 -\nnₐ\n',
            'unmatched open on candidate line': proof.replace('nₐ\n  )', 'nₐ (\n  )'),
            'closes pre-existing delimiter on candidate line': proof.replace('nₐ\n  )', 'nₐ )'),
            'comment on candidate line': proof.replace('nₐ\n  )', 'nₐ -- a root\n  )'),
            'command on candidate line': proof.replace('nₐ\n  )', 'nₐ ) open Nat\n'),
            'operator without operand': proof.replace('nₐ\n  )', 'nₐ -\n  )'),
            'outside named proof': proof.replace(NAME, NAME + '_other'),
            'unknown term keyword': proof.replace('nₐ\n  )', 'by exact nₐ\n  )'),
            'not an operand slot': proof.replace(' -\nnₐ', '\nnₐ'),
            'independent hold': '-- please visit\n' + proof,
        }
        covers = runpy.run_path(str(TOOLS / 'read-col0.py'))['covers']
        for label, source in cases.items():
            with self.subTest(reason=label):
                raw = source.encode()
                baseline = call(raw)
                self.assertEqual(baseline['decision'], 'HOLD')
                trial = call(raw, 'rd-2')
                self.assertEqual(state(trial), state(baseline))
                col0 = {row[0] for row in baseline['shapes'] if row[1] == 'COL0'}
                self.assertEqual(covers(raw, NAME.encode(), col0), label == 'independent hold')
                if label == 'independent hold':
                    self.assertEqual([row[1] for row in trial['shapes']], ['ADDR', 'COL0'])

    def test_statement_operand_stays_held(self):
        raw = (f'theorem {NAME} (nₐ : Nat) : (0 -\nnₐ\n  ) = 0 - nₐ := Eq.refl (0 - nₐ)\n').encode()
        self.assertEqual(call(raw)['shapes'], [[2, 'COL0', 'ident', 'sym']])
        self.assertEqual(state(call(raw, 'rd-2')), state(call(raw)))

    def test_crlf_is_bound_to_original_bytes(self):
        raw = generated().replace('\n', '\r\n').encode()
        trial = call(raw, 'rd-2')
        self.assertEqual(trial['decision'], 'UNION')
        self.assertEqual(trial['binding'][2], hashlib.sha256(raw).hexdigest())

    def test_every_finding_before_receipt_truncation(self):
        proof = HEADER + '  Eq.refl (0 -\n' + 'nₐ -\n' * 34 + 'nₐ\n  )\n'
        trial = call(proof.encode(), 'rd-2')
        self.assertEqual((trial['baseline']['nshapes'], trial['operand_shapes'], trial['decision']), (35, 35, 'UNION'))
        for tail in ('-- please visit\n', '-- tally\x01\n', 'unknownTerm\n'):
            with self.subTest(tail=tail):
                raw = (proof + tail).encode()
                baseline = call(raw)
                trial = call(raw, 'rd-2')
                self.assertEqual(len(baseline['shapes']), 32)
                self.assertEqual(state(trial), state(baseline))
                self.assertEqual(trial['decision'], 'HOLD')

    def test_old_union_classes_survive_a_clearance(self):
        raw = ('-- the structure of a sum\n' + generated()).encode()
        self.assertEqual(call(raw, 'rd-2')['classes'], ['comment-word', 'structural-continuation'])

    def test_other_decisions_and_checker_are_independent(self):
        for raw in (b'theorem a : True := True.intro\n', b'theorem a : True := True.intro -- the structure\n', b'\xff'):
            with self.subTest(raw=raw):
                baseline = call(raw)
                trial = call(raw, 'rd-2')
                digest = hashlib.sha256(json.dumps(state(baseline), sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                self.assertEqual(trial['baseline'], digest)
                self.assertEqual(state(trial), state(baseline))


PRODUCERS = ('.github/workflows/authoritative.yml', '.github/scripts/outside-guard.mjs',
             'tools/read-decision.py', 'tools/outside-read.py', 'tools/read-receipt.sh',
             'tools/read-sandbox.sh', 'tools/read-parse.sh', 'tools/read-col0.py')


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name)
        cls.base = cls.root / 'base'
        # A private producer tree for publisher tests, including new, unlanded blobs.
        for producer in PRODUCERS:
            copy = cls.base / producer
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(TOOLS.parent / producer, copy)
        def git(*args):
            return subprocess.check_output(['git', '-C', str(cls.base), *args], stderr=subprocess.PIPE).decode().strip()
        git('init', '-q')
        git('add', '--', *PRODUCERS)
        git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@invalid', '-c', 'commit.gpgSign=false',
            'commit', '-qm', 'Team fixture producers')
        cls.base_id = git('rev-parse', 'HEAD')

    def publish(self, raw, version='rd-2', run=41, edits=None, env_edits=None, status='0'):
        folder = self.root
        proof = folder / 'proof.lean'
        proof.write_bytes(raw)
        d = call(raw, version, run=run)
        if edits:
            edits(d)
        (folder / 'decision.json').write_text(json.dumps(d) + '\n')
        (folder / 'status').write_text(status)
        blob = subprocess.check_output(['git', 'hash-object', str(proof)]).decode().strip()
        sha = hashlib.sha256(raw).hexdigest()
        path = 'lean/PEqualNP/Outside/' + STEM + '.lean'
        head = 'b' * 40
        for field, value in [('pr.file', path), ('pr.head', head), ('pr.blob', blob)]:
            (folder / field).write_text(value)
        record = dict(pr=7, gap='L-balance', kind='check', file=path, head=head, blob=blob, file_sha256=sha,
                      children=0, statement_sha256='a' * 64, last_sha256='b' * 64, manifest_sha256='c' * 64,
                      children_sha256=hashlib.sha256(b'').hexdigest(), verdict='ACCEPTED')
        env = dict(os.environ, PR='7', GAP='L-balance', READ=version, CHECK_ORIGIN=f'{run}.2',
                   GITHUB_RUN_ID=str(run), GITHUB_RUN_ATTEMPT='2', GITHUB_SHA=self.base_id,
                   GITHUB_REPOSITORY='team/test', CHECK_RECORD=json.dumps(record))
        env.update(env_edits or {})
        p = subprocess.run(['bash', str(TOOLS / 'read-receipt.sh'), str(folder / 'decision.json'), str(folder / 'status'),
                            str(proof), str(folder), str(self.base)], capture_output=True, text=True, env=env)
        if p.returncode:
            return None
        self.assertEqual(p.stderr, '')
        return json.loads(p.stdout.removeprefix('READ-RECEIPT '))

    def test_publisher_binds_check_attempt_bytes_name_and_status(self):
        raw = generated().encode()
        receipt = self.publish(raw)
        self.assertEqual(receipt['decision'], 'UNION')
        self.assertEqual(set(receipt['producer']), set(PRODUCERS))
        self.assertEqual(receipt['check']['verdict'], 'ACCEPTED')
        for i, bad in enumerate(['42', '1', 'e' * 64, 'e' * 64]):
            with self.subTest(binding=i):
                rc = self.publish(raw, edits=lambda d: d['binding'].__setitem__(i, bad))
                self.assertEqual(rc['shapes'], [[0, 'ERROR', 'empty', 'empty']])
        self.assertEqual(self.publish(raw, status='137')['decision'], 'HOLD')
        self.assertIsNone(self.publish(raw, env_edits={'CHECK_ORIGIN': '41.1'}))
        self.assertIsNone(self.publish(raw, env_edits={'CHECK_ORIGIN': '40.2'}))
        self.assertIsNone(self.publish(raw, env_edits={'CHECK_RECORD': '{}'}))
        for edits in (lambda d: d['baseline']['shapes'][0].__setitem__(1, 'ADDR'),
                      lambda d: d.update(operand_shapes=0),
                      lambda d: d.update(classifier='rd-1')):
            self.assertEqual(self.publish(raw, edits=edits)['decision'], 'HOLD')

    def shadow(self, receipts, good=True):
        stream = ''.join('READ-RECEIPT ' + json.dumps(r) + '\n' for r in receipts)
        p = subprocess.run([sys.executable, '-I', '-S', str(SHADOW)], input=stream, capture_output=True, text=True)
        if good:
            self.assertEqual(p.returncode, 0, p.stderr)
            return json.loads(p.stdout)
        self.assertNotEqual(p.returncode, 0)

    def test_historical_shapes_bound_the_count(self):
        raw = generated().encode()
        old = self.publish(raw, 'rd-1')
        held = self.publish(b'-- please visit\n' + raw, 'rd-1', run=42)
        plain = self.publish(b'theorem short : True := True.intro\n', 'rd-1', run=43)
        report = self.shadow([old, held, plain, old])
        self.assertEqual([report[k] for k in ('files', 'verified_clearances', 'unchanged', 'unresolved')], [3, 0, 2, 1])
        self.assertIsNone(report['exact_clearances'])

    def test_same_attempt_pair_and_differential_audit(self):
        raw = generated().encode()
        old = self.publish(raw, 'rd-1')
        new = self.publish(raw)
        held = self.publish(b'-- please visit\n' + raw, run=42)
        plain = self.publish(b'theorem short : True := True.intro\n', run=43)
        report = self.shadow([held, old, new, new, plain])
        self.assertEqual([report[k] for k in ('files', 'exact_clearances', 'unchanged', 'unresolved')], [3, 1, 2, 0])
        self.assertEqual(report['checker_verdict_mismatches'], 0)
        self.shadow([old, {**new, 'check': {**new['check'], 'last_sha256': 'f' * 64}}], good=False)
        self.shadow([{**new, 'producer': {**new['producer'], 'tools/read-col0.py': '0' * 40}}], good=False)
        self.shadow([old, {**new, 'binding': ['41', '3', *new['binding'][2:]]}], good=False)
        self.shadow([old, {**new, 'check': {**new['check'], 'verdict': 'REJECTED'}}], good=False)
        self.shadow([{**held, 'decision': 'UNION', 'nshapes': 0, 'shapes': [], 'classes': ['structural-continuation']}], good=False)
        self.shadow([old, {**new, 'baseline': {**new['baseline'], 'shapes': [[123, 'COL0', 'ident', 'sym']]}}], good=False)



if __name__ == '__main__':
    unittest.main()
