// node --test check-lean-config.test.mjs
// The build-configuration check of tools/check-lean.mjs (configFault), on local git fixtures only.
//
// check-lean.mjs runs as a script from its first line, so it cannot be imported. This suite reads the block between
// "---- configFault: BEGIN" and "---- configFault: END" as text and runs it with the few names it uses (spawnSync,
// lstatSync, join, TREE, LEAN_DIR, GIT_TIMEOUT_MS). The timeout is a constant of THIS suite passed into the block; the
// checker reads no environment variable for it. CHECK_LEAN_UNDER_TEST=orig runs the same cases on check-lean.orig.mjs
// (whose lines 103-112 are cut out the same way), to show which cases fail before the change.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { chmodSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, unlinkSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const ORIG = process.env.CHECK_LEAN_UNDER_TEST === 'orig';
const SOURCE = readFileSync(join(HERE, ORIG ? 'check-lean.orig.mjs' : 'check-lean.mjs'), 'utf8');
const TEST_TIMEOUT_MS = 1500;
// Hermetic git: no global or system configuration of the machine running the suite.
process.env.GIT_CONFIG_GLOBAL = '/dev/null';
process.env.GIT_CONFIG_NOSYSTEM = '1';
const REAL_GIT = spawnSync('/bin/sh', ['-c', 'command -v git'], { encoding: 'utf8' }).stdout.trim();

const block = () => {
  if (!ORIG) {
    const a = SOURCE.indexOf('// ---- configFault: BEGIN'); const b = SOURCE.indexOf('// ---- configFault: END');
    assert.ok(a > 0 && b > a, 'the configFault block markers are in check-lean.mjs');
    return SOURCE.slice(a, b) + '\nreturn { configFault, configFaultText };';
  }
  const a = SOURCE.indexOf("const CONFIG = ['lean/lakefile.toml'"); const b = SOURCE.indexOf('\n};\n', a);
  assert.ok(a > 0 && b > a);
  const body = SOURCE.slice(a, b + 4).replace('timeout: 60000', 'timeout: GIT_TIMEOUT_MS');
  assert.ok(body.includes('timeout: GIT_TIMEOUT_MS'));
  // The original caller's words (line 114 of check-lean.orig.mjs).
  return `${body}\nconst configFaultText = (c) => \`the build configuration of the judged tree (\${TREE}) is not the committed one: \${c}. Restore it, then run again.\`;
return { configFault, configFaultText };`;
};
const BLOCK = block();
const { existsSync } = await import('node:fs');

// Run the check on a tree; `path` replaces PATH for the check's git calls only.
const judge = (tree, path) => {
  const spawn = (cmd, args, opts) => spawnSync(cmd, args, path === undefined ? opts : { ...opts, env: { ...process.env, PATH: path } });
  const make = new Function('spawnSync', 'lstatSync', 'existsSync', 'join', 'TREE', 'LEAN_DIR', 'GIT_TIMEOUT_MS', BLOCK);
  const { configFault, configFaultText } = make(spawn, lstatSync, existsSync, join, tree, join(tree, 'lean'), TEST_TIMEOUT_MS);
  const c = configFault();
  return c === null ? null : configFaultText(c);
};

const ROOT = mkdtempSync(join(HERE, 'fx-'));
test.after(() => rmSync(ROOT, { recursive: true, force: true }));
let n = 0;
const g = (tree, ...args) => {
  const r = spawnSync(REAL_GIT, ['-C', tree, '-c', 'user.name=fixture', '-c', 'user.email=fixture@invalid', '-c', 'commit.gpgsign=false', ...args], { encoding: 'utf8' });
  assert.equal(r.status, 0, `git ${args.join(' ')}: ${r.stderr}`);
  return r.stdout;
};
const FILES = { 'lean/lakefile.toml': 'name = "x"\n[[lean_lib]]\nname = "PEqualNP"\n', 'lean/lake-manifest.json': '{"version": 7, "packages": []}\n', 'lean/lean-toolchain': 'leanprover/lean4:v4.0.0\n' };
// A committed tree with the three files (all of them, unless `only` names fewer) and one other file.
const fixture = ({ only = Object.keys(FILES), attrs = null, exec = [] } = {}) => {
  const t = join(ROOT, `t${n++}`);
  mkdirSync(join(t, 'lean'), { recursive: true });
  g(t, 'init', '-q');
  if (attrs) writeFileSync(join(t, '.gitattributes'), attrs);
  writeFileSync(join(t, 'README'), 'x\n');
  for (const f of only) { writeFileSync(join(t, f), FILES[f]); if (exec.includes(f)) chmodSync(join(t, f), 0o755); }
  g(t, 'add', '-A'); g(t, 'commit', '-q', '-m', 'fixture');
  return t;
};
// A git on PATH that sleeps (longer than the test timeout) on the named subcommands and is the real git otherwise.
const stub = (sleepOn) => {
  const d = join(ROOT, `bin${n++}`); mkdirSync(d);
  const cond = sleepOn === '*' ? 'true' : `case " $* " in *" ${sleepOn} "*) true ;; *) false ;; esac`;
  writeFileSync(join(d, 'git'), `#!/bin/sh\nif ${cond}; then exec sleep 5; fi\nexec ${REAL_GIT} "$@"\n`, { mode: 0o755 });
  return `${d}:/usr/bin:/bin`;
};
const REFUSED = /is not the committed one/;

test('unchanged files pass', () => { assert.equal(judge(fixture()), null); });

test('FAIL BEFORE / PASS AFTER: unchanged files pass while `git diff` would not answer in time', () => {
  assert.equal(judge(fixture(), stub('diff')), null);
});

test("FAIL BEFORE / PASS AFTER: after the workflow's chmod -R moved every ctime, unchanged files pass and git's index is not touched", () => {
  const t = fixture();
  spawnSync('/bin/chmod', ['-R', 'g+w', t]);                 // 0664: so that go-w below changes every mode, and every ctime
  const before = lstatSync(join(t, 'lean/lakefile.toml'), { bigint: true }).ctimeNs;
  const r = spawnSync('/bin/sh', ['-c', 'sleep 1.1; /bin/chmod -R a+rX,go-w "$0"', t]);  // the workflow's lock step, line 355
  assert.equal(r.status, 0);
  assert.notEqual(lstatSync(join(t, 'lean/lakefile.toml'), { bigint: true }).ctimeNs, before, 'the chmod moved the ctime');
  const index = () => lstatSync(join(t, '.git/index'), { bigint: true }).mtimeNs;
  const i0 = index();
  assert.equal(judge(t), null);
  assert.equal(index(), i0, 'the check rewrote git\'s index (a whole-index refresh)');
});

test('a git that does not answer is its own fault, never "not the committed one"', () => {
  const text = judge(fixture(), stub('*'));
  assert.match(text ?? '', /^git did not answer within 1\.5 s while reading the build configuration; nothing was judged$/);
  assert.doesNotMatch(text, REFUSED);
});

test('a git that cannot start is its own fault, never "not the committed one"', () => {
  const empty = join(ROOT, `empty${n++}`); mkdirSync(empty);
  const text = judge(fixture(), empty);
  assert.match(text ?? '', /^git could not run while reading the build configuration \(ENOENT\); nothing was judged$/);
});

const refused = (name, change, opts) => test(`refused: ${name}`, () => {
  const t = fixture(opts); change(t);
  assert.match(judge(t) ?? 'PASSED', REFUSED);
});
refused('content changed', (t) => writeFileSync(join(t, 'lean/lakefile.toml'), FILES['lean/lakefile.toml'] + '# more\n'));
refused('content changed, same size and mtime', (t) => {
  const p = join(t, 'lean/lean-toolchain'); const before = lstatSync(p);
  writeFileSync(p, FILES['lean/lean-toolchain'].replace('v4.0.0', 'v4.0.1'));
  spawnSync('/usr/bin/touch', ['-m', '-d', new Date(before.mtimeMs).toISOString().slice(0, 19), p]);
});
refused('file missing', (t) => unlinkSync(join(t, 'lean/lake-manifest.json')));
refused('a link in its place (same bytes behind it)', (t) => {
  const p = join(t, 'lean/lakefile.toml'); writeFileSync(join(t, 'copy.toml'), FILES['lean/lakefile.toml']);
  unlinkSync(p); symlinkSync('../copy.toml', p);
});
refused('a directory in its place', (t) => { const p = join(t, 'lean/lean-toolchain'); unlinkSync(p); mkdirSync(p); });
refused('the execute bit set on a 100644 file', (t) => chmodSync(join(t, 'lean/lakefile.toml'), 0o755));
refused('the execute bit cleared on a 100755 file', (t) => chmodSync(join(t, 'lean/lean-toolchain'), 0o644), { exec: ['lean/lean-toolchain'] });
refused('not committed: untracked', (t) => writeFileSync(join(t, 'lean/lake-manifest.json'), FILES['lean/lake-manifest.json']),
  { only: ['lean/lakefile.toml', 'lean/lean-toolchain'] });
refused('not committed: staged only', (t) => {
  writeFileSync(join(t, 'lean/lake-manifest.json'), FILES['lean/lake-manifest.json']); g(t, 'add', 'lean/lake-manifest.json');
}, { only: ['lean/lakefile.toml', 'lean/lean-toolchain'] });
refused('lean/lakefile.lean beside them', (t) => writeFileSync(join(t, 'lean/lakefile.lean'), '-- x\n'));
refused('HEAD unborn (nothing committed)', (t) => {
  rmSync(join(t, '.git'), { recursive: true }); g(t, 'init', '-q'); g(t, 'add', '-A');
});

// Stricter than the old check (each passed it): the new check refuses them.
refused('stricter: a dangling link named lean/lakefile.lean', (t) => symlinkSync('nowhere', join(t, 'lean/lakefile.lean')));
refused('stricter: bytes on disk differ, equal after the .gitattributes eol filter (CRLF on disk, text eol=lf)',
  (t) => writeFileSync(join(t, 'lean/lakefile.toml'), FILES['lean/lakefile.toml'].replace(/\n/g, '\r\n')),
  { attrs: 'lean/* text eol=lf\n' });
refused('stricter: the execute bit set for group/other only on a 100644 file', (t) => chmodSync(join(t, 'lean/lakefile.toml'), 0o654));
