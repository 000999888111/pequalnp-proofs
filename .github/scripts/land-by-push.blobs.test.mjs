// BATCH-FROM-BLOBS (1 Dec, drain-eng): the 'blobs' shape on local repositories, in the style of land-by-push.test.mjs. No head is
// fetched; the pulls read (state, head, changed files, the blob at head:path) is a stub answered from the local remote, as GraphQL
// answers it. node --test .github/scripts/land-by-push.blobs.test.mjs
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, mkdirSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { run } from './land-by-push.mjs';

process.env.LAND_TEST_FILE_TRANSPORT = '1';
const ENV = { PATH: '/usr/bin:/bin', GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: '/dev/null', LC_ALL: 'C' };
const ID = (name = 'Some One', email = 'someone@users.noreply.example') => ({ GIT_AUTHOR_NAME: name, GIT_AUTHOR_EMAIL: email, GIT_COMMITTER_NAME: name, GIT_COMMITTER_EMAIL: email, GIT_AUTHOR_DATE: '1700000000 +0000', GIT_COMMITTER_DATE: '1700000000 +0000' });
const g = (dir, args, env = {}) => execFileSync('git', ['-C', dir, ...args], { env: { ...ENV, ...ID(), ...env }, encoding: 'utf8' }).replace(/\n$/, '');
const P = (n) => `lean/PEqualNP/Outside/L_meta_${n}.lean`;
function world() {
  const root = mkdtempSync(join(tmpdir(), 'lbpb-')); const work = join(root, 'work'), remote = join(root, 'remote.git');
  mkdirSync(work); g(root, ['init', '-q', '--bare', '-b', 'main', remote]);
  for (const k of ['uploadpack.allowAnySHA1InWant', 'uploadpack.allowFilter']) g(root, ['--git-dir', remote, 'config', k, 'true']);
  g(work, ['init', '-q', '-b', 'main']); mkdirSync(join(work, 'lean/PEqualNP/Outside'), { recursive: true });
  writeFileSync(join(work, 'README'), 'base\n'); writeFileSync(join(work, P(1)), 'theorem a : True := trivial\n');
  g(work, ['add', '-A']); g(work, ['commit', '-q', '-m', 'base']); g(work, ['remote', 'add', 'origin', remote]); g(work, ['push', '-q', 'origin', 'main']);
  return { root, work, remote, n: 100, closed: new Set() };
}
// a pull request: `commits` commits on a branch off main, the last adding P(n) (and `extra` more files); refs/pull/<n>/head
function pr(w, { msg = 'Prove a step', commits = 1, extra = 0, step } = {}) {
  const n = String(++w.n); g(w.work, ['checkout', '-q', '-B', `b${n}`, 'main']);
  for (let i = 1; i < commits; i++) { writeFileSync(join(w.work, P(n)), `-- draft ${i}\n`); g(w.work, ['add', P(n)]); g(w.work, ['commit', '-q', '-m', `draft ${i}`]); }
  writeFileSync(join(w.work, P(n)), `theorem t${n} : True := trivial\n`); g(w.work, ['add', P(n)]);
  for (let i = 0; i < extra; i++) { writeFileSync(join(w.work, P(`${n}x${i}`)), '-- more\n'); g(w.work, ['add', P(`${n}x${i}`)]); }
  g(w.work, ['commit', '-q', '-m', msg]);
  const head = g(w.work, ['rev-parse', 'HEAD']); g(w.work, ['push', '-q', 'origin', `HEAD:refs/pull/${n}/head`]); g(w.work, ['checkout', '-q', 'main']);
  return { pr: n, head, step: step ?? `L-meta-${n}`, path: P(n), blob: g(w.remote, ['rev-parse', `${head}:${P(n)}`]), login: 'someone' };
}
// the pulls read, as GraphQL answers it: the files are the pull request's whole change against main (the host's own view)
const pulls = (w) => (list) => Object.fromEntries(list.map((e) => {
  const head = g(w.remote, ['rev-parse', `refs/pull/${e.pr}/head`]); const base = g(w.remote, ['merge-base', 'main', head]);
  const d = g(w.remote, ['diff-tree', '-r', '--no-renames', '--name-status', base, head]).split('\n').filter(Boolean).map((l) => l.split('\t'));
  let blob = null; try { blob = g(w.remote, ['rev-parse', `${e.head}:${e.path}`]); } catch { /* none */ }
  return [e.pr, { state: w.closed.has(e.pr) ? 'CLOSED' : 'OPEN', head, files: d.length, path: d[0]?.[1], type: d[0]?.[0] === 'A' ? 'ADDED' : 'MODIFIED', blob }];
}));
function land(w, list, opts = {}) {
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-'));
  const res = run({ dir, remote: w.remote, listJson: JSON.stringify(list), shape: 'blobs', ourCommit: true, pullsOfMany: pulls(w), parentsOf: () => { throw new Error('no head read in blobs'); }, log: (s) => lines.push(s), waitMs: () => 0, ...opts });
  return { res, text: lines.join('\n'), main: g(w.remote, ['rev-parse', 'main']) };
}
const why = (res, n) => res.find((r) => r.pr === n)?.why ?? 'landed';

test('blobs: three pull requests (a multi-line message, a two-commit head) land by ONE commit of ours; no head enters main', () => {
  const w = world(); const old = g(w.remote, ['rev-parse', 'main']);
  const list = [pr(w), pr(w, { msg: 'line one\n\nline two' }), pr(w, { commits: 2 })];
  const { res, text, main } = land(w, list);
  assert.deepEqual(res.map((r) => r.landed), [true, true, true]);
  assert.equal(g(w.remote, ['rev-list', '--parents', '-n', '1', main]).split(' ').length, 2, 'one parent');
  assert.equal(g(w.remote, ['rev-parse', `${main}^`]), old);
  assert.equal(g(w.remote, ['log', '-1', '--format=%cn <%ce>', main]), 'pequalnp <noreply@pequalnp.com>');
  for (const e of list) assert.equal(g(w.remote, ['rev-parse', `${main}:${e.path}`]), e.blob);
  for (const e of list) assert.throws(() => g(w.remote, ['merge-base', '--is-ancestor', e.head, main]), 'the head is not on main');
  assert.equal(g(w.remote, ['diff-tree', '-r', '--name-only', old, main]).split('\n').sort().join(','), list.map((e) => e.path).sort().join(','));
  for (const e of list) assert.match(text, new RegExp(`^landed #${e.pr} by our commit: its pull request stays open$`, 'm'));
});

test('blobs: a moved head, a closed pull request, two files, other content, a path on main: each left out; the good one lands', () => {
  const w = world();
  const good = pr(w), moved = pr(w), closed = pr(w), two = pr(w, { extra: 1 }), other = pr(w), onmain = pr(w);
  g(w.work, ['checkout', '-q', `b${moved.pr}`]); writeFileSync(join(w.work, 'README'), 'x\n'); g(w.work, ['commit', '-qam', 'more']); g(w.work, ['push', '-q', '-f', 'origin', `HEAD:refs/pull/${moved.pr}/head`]); g(w.work, ['checkout', '-q', 'main']);
  w.closed.add(closed.pr);
  other.blob = good.blob;
  g(w.work, ['checkout', '-q', 'main']); writeFileSync(join(w.work, onmain.path), 'x\n'); g(w.work, ['add', onmain.path]); g(w.work, ['commit', '-q', '-m', 'lander']); g(w.work, ['push', '-q', 'origin', 'main']);
  const { res } = land(w, [good, moved, closed, two, other, onmain]);
  assert.equal(why(res, good.pr), 'landed');
  assert.equal(why(res, moved.pr), 'the pull request head moved after the check');
  assert.equal(why(res, closed.pr), 'the pull request is not open');
  assert.equal(why(res, two.pr), 'the pull request does not add exactly the listed file');
  assert.equal(why(res, other.pr), 'the added file is not the listed content');
  assert.equal(why(res, onmain.pr), 'the path already exists on main');
});

test('blobs: main moved under the push: rebuilt on the new tip and landed once', () => {
  const w = world(); const list = [pr(w), pr(w)];
  const before = (attempt) => { if (attempt === 1) { g(w.work, ['checkout', '-q', 'main']); writeFileSync(join(w.work, 'README'), 'moved\n'); g(w.work, ['commit', '-qam', 'moved']); g(w.work, ['push', '-q', 'origin', 'main']); } };
  let reads = 0; const p = pulls(w);
  const { res, text } = land(w, list, { beforePush: before, pullsOfMany: (l) => { reads++; return p(l); } });
  assert.deepEqual(res.map((r) => r.landed), [true, true]);
  assert.equal(reads, 1, 'the pulls are read once a run; the retry re-checks only the tip');
  assert.match(text, /attempt 1: .*refused, not a fast-forward/); assert.match(text, /attempt 2: .*pushed/);
});

test('blobs without the our-commit switch is refused before anything is read', () => {
  const w = world();
  assert.throws(() => land(w, [pr(w)], { ourCommit: false }), /needs the switch LAND_OUR_COMMIT/);
});
