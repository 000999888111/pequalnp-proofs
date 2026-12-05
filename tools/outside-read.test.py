#!/usr/bin/env python3
"""Tests of tools/outside-read.py's size limit:  python3 -I tools/outside-read.test.py

(CERT-ROUTE CAP, P0 6b13476e) A file flags 'larger than 512 KiB' over 524288 bytes by default, and 'larger than 16 MiB'
over 16777216 bytes when the runner passes --max-bytes 16777216 (read_bytes(..., max_bytes=16777216)). No other value
is taken. Exit 0 all hold, 1 not.
"""
import importlib.util, io, contextlib, os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
READER = os.path.join(HERE, 'outside-read.py')
HEAD = 'import Mathlib\nimport PEqualNP.Library.LRAT.LinkNot\n\nnamespace PEqualNP.Outside.L_x_1\n\ndef cert : List (List Int) := [\n'
ROW = '  [12, -345, 678, 0, 9012, -3456, 0],\n'
TAIL = '  [0]]\n\nend PEqualNP.Outside.L_x_1\n\ntheorem PEqualNP.Outside.L_x_1 : True := trivial\n'


def certificate(n):
    """A plain certificate-shaped file of about n bytes (rows of numbers, as the certificate route carries)."""
    return (HEAD + ROW * ((n - len(HEAD) - len(TAIL)) // len(ROW)) + TAIL).encode()


def cli(raw, *extra):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'L_x_1.lean')
        with open(f, 'wb') as h: h.write(raw)
        r = subprocess.run([sys.executable, '-I', READER, f, '--all', *extra], capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout


def reader():
    spec = importlib.util.spec_from_file_location('outside_read', READER)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m


class Long(bytes):
    """Bytes that report a length of 17,000,000: the size rule reads only len(raw), and the rest of the reader sees the
    small text (bytes.replace returns plain bytes). A real 17 MB file costs the reader about 14 CPU s, over the local
    budget of one test run; the 600 KB file below is a real file end to end."""
    def __len__(self): return 17_000_000


class Size(unittest.TestCase):
    def test_600k_flags_by_default_and_not_at_16_mib(self):
        raw = certificate(600_000); self.assertGreater(len(raw), 524288); self.assertLess(len(raw), 600_001)
        code, out = cli(raw)
        self.assertEqual(code, 1, out); self.assertIn('\n  larger than 512 KiB\n', out)
        code, out = cli(raw, '--max-bytes', '524288')
        self.assertEqual(code, 1, out); self.assertIn('\n  larger than 512 KiB\n', out)
        code, out = cli(raw, '--max-bytes', '16777216')
        self.assertEqual(code, 0, out); self.assertTrue(out.startswith('PLAIN'), out)

    def test_a_small_file_is_plain_at_both(self):
        raw = certificate(4000)
        for extra in ((), ('--max-bytes', '16777216')):
            code, out = cli(raw, *extra); self.assertEqual(code, 0, out)

    def test_17mb_flags_at_both(self):
        rd = reader()
        raw = Long(certificate(4000))
        for kw, label in (({}, 'larger than 512 KiB'), ({'max_bytes': 524288}, 'larger than 512 KiB'),
                          ({'max_bytes': 16777216}, 'larger than 16 MiB')):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf): code = rd.read_bytes(raw, True, **kw)
            self.assertEqual(code, 1, buf.getvalue()); self.assertEqual(buf.getvalue().split('\n')[1], '  ' + label)

    def test_only_the_two_limits_are_taken(self):
        raw = certificate(4000)
        for extra in (('--max-bytes',), ('--max-bytes', '1000000'), ('--max-bytes', '0x1000000'), ('--max-bytes', '16777217')):
            with self.subTest(extra=extra):
                code, out = cli(raw, *extra); self.assertEqual(code, 2, out)
        rd = reader()
        for bad in (0, 1000000, 16777217, '16777216', None):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                rd.read_bytes(b'theorem a : True := trivial\n', True, bad)


if __name__ == '__main__':
    sys.exit(0 if unittest.main(exit=False, verbosity=2).result.wasSuccessful() else 1)
