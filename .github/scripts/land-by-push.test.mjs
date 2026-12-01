// Tests of land-by-push.mjs on local repositories: the red team's rehearsal list (2026-11-24 19:56 UTC), each case
// in its own pull request ref of a local bare "remote". node --test .github/scripts/land-by-push.test.mjs
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, mkdirSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { run as runAny, parseList, checkCommitText, reserved, LeftOut, MAX_ENTRIES, pushStatus, MAX_TRIES, pushKind, remoteRejected, RETRY_REMOTE_REJECTED_IF_MAIN_MOVED, MAX_REMOTE_RETRIES, OUR_COMMIT, MAX_PARENTS } from './land-by-push.mjs';

process.env.LAND_TEST_FILE_TRANSPORT = '1';
// The cases above the ONE TREE section are the CHAIN's (the fallback shape), as they were; the octopus (the default)
// has its own cases at the end, and the parity case holds both shapes to the same per-head results.
// The cases above keep testing the our-commit path (switched OFF in production by OUR_COMMIT, redteam-1's option (a)):
// ourCommit: true turns it on in the suite only. The production default is tested at the end ('option a').
const run = (o) => runAny({ shape: 'chain', ourCommit: true, ...o });
const ENV = { PATH: '/usr/bin:/bin', GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: '/dev/null', LC_ALL: 'C' };
const ID = (name = 'Some One', email = 'someone@users.noreply.example') => ({ GIT_AUTHOR_NAME: name, GIT_AUTHOR_EMAIL: email, GIT_COMMITTER_NAME: name, GIT_COMMITTER_EMAIL: email, GIT_AUTHOR_DATE: '1700000000 +0000', GIT_COMMITTER_DATE: '1700000000 +0000' });
const g = (dir, args, env = {}) => execFileSync('git', ['-C', dir, ...args], { env: { ...ENV, ...ID(), ...env }, encoding: 'utf8' }).replace(/\n$/, '');
const P = (n) => `lean/PEqualNP/Outside/L_meta_${n}.lean`;

// A work repository with main, and a bare remote it pushes to.
function world() {
  const root = mkdtempSync(join(tmpdir(), 'lbp-'));
  const work = join(root, 'work'), remote = join(root, 'remote.git');
  mkdirSync(work);
  g(root, ['init', '-q', '--bare', '-b', 'main', remote]);
  g(root, ['--git-dir', remote, 'config', 'uploadpack.allowAnySHA1InWant', 'true']);  // as the service allows a fetch by hash
  g(root, ['--git-dir', remote, 'config', 'uploadpack.allowFilter', 'true']);          // as the service allows a filtered fetch
  g(work, ['init', '-q', '-b', 'main']);
  mkdirSync(join(work, 'lean/PEqualNP/Outside'), { recursive: true });
  writeFileSync(join(work, 'README'), 'base\n');
  writeFileSync(join(work, P(1)), 'theorem a : True := trivial\n');
  g(work, ['add', '-A']); g(work, ['commit', '-q', '-m', 'base']);
  g(work, ['remote', 'add', 'origin', remote]); g(work, ['push', '-q', 'origin', 'main']);
  return { root, work, remote, n: 100 };
}
// A pull request ref built by `make(work)` on a branch off main; returns an entry for the list.
function pr(w, make, { path, step = 'L-meta-9' } = {}) {
  const n = String(++w.n);
  g(w.work, ['checkout', '-q', '-B', `b${n}`, 'main']);
  const file = make(w.work, n);
  const head = g(w.work, ['rev-parse', 'HEAD']);
  const p = path ?? file;
  const blob = g(w.work, ['rev-parse', `HEAD:${p}`]);
  g(w.work, ['push', '-q', 'origin', `HEAD:refs/pull/${n}/head`]);
  g(w.work, ['checkout', '-q', 'main']);
  return { pr: n, head, step, path: p, blob, login: 'someone' };
}
const add = (msg = 'Prove a step', env = {}) => (work, n) => {
  writeFileSync(join(work, P(n)), `theorem t${n} : True := trivial\n`);
  g(work, ['add', P(n)]); g(work, ['commit', '-q', '-m', msg], env); return P(n);
};
function land(w, list, extra, opts = {}) {
  const lines = [];
  const dir = mkdtempSync(join(w.root, 'store-'));
  const parentsOf = (sha) => g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  const res = run({ dir, remote: w.remote, listJson: JSON.stringify(list), extraNames: extra, parentsOf, log: (s) => lines.push(s), waitMs: () => 0, ...opts });
  return { res, dir, text: lines.join('\n'), main: g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']) };
}
const why = (res, n) => res.find((r) => r.pr === n)?.why ?? 'landed';

test('a good single-commit head lands, and main contains it with our merge message', () => {
  const w = world(); const e = pr(w, add());
  const { res, main } = land(w, [e]);
  assert.equal(why(res, e.pr), 'landed');
  assert.ok(g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', e.head, main]) === '');
  assert.equal(g(w.root, ['--git-dir', w.remote, 'log', '-1', '--format=%s|%an', main]), `Land L-meta-9 (#${e.pr}) by someone|pequalnp`);
});

test('three good heads land in one push, in the list order', () => {
  const w = world(); const a = pr(w, add()), b = pr(w, add()), c = pr(w, add());
  const { res, main } = land(w, [a, b, c]);
  assert.deepEqual(res.map((r) => r.landed), [true, true, true]);
  assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-list', '--count', '--merges', main]), '3');
});

test('each rehearsal case is LEFT OUT with its fixed reason, and the good one beside them still lands', () => {
  const w = world();
  const good = pr(w, add());
  const two = pr(w, (work, n) => { add('first')(work, n); writeFileSync(join(work, P(n)), 'theorem x : True := trivial\n'); g(work, ['commit', '-qam', 'second']); return P(n); });
  const merge = pr(w, (work, n) => { g(work, ['checkout', '-q', '-b', `side${n}`]); writeFileSync(join(work, 'side'), 's\n'); g(work, ['add', 'side']); g(work, ['commit', '-qm', 'side']); g(work, ['checkout', '-q', `b${n}`]); add()(work, n); g(work, ['merge', '-q', '--no-ff', '-m', 'merge', `side${n}`]); return P(n); });
  const second = pr(w, (work, n) => { writeFileSync(join(work, 'extra.txt'), 'x\n'); g(work, ['add', 'extra.txt']); return add()(work, n); });
  const addRemove = pr(w, (work, n) => { writeFileSync(join(work, 'junk.bin'), 'j\n'); g(work, ['add', 'junk.bin']); g(work, ['commit', '-qm', 'junk']); g(work, ['rm', '-q', 'junk.bin']); return add()(work, n); });
  const wrongHash = { ...pr(w, add()), blob: 'f'.repeat(40) };
  const moved = pr(w, add()); const movedEntry = { ...moved, head: 'e'.repeat(40) };
  const link = pr(w, add('see https://example.com for the idea'));
  const ctrl = pr(w, add('a\u0007bell'));
  const long = pr(w, add('x'.repeat(500)));
  const dressed = pr(w, add('Prove a step', { GIT_AUTHOR_NAME: 'pequalnp bot' }));
  const exists = pr(w, (work) => { writeFileSync(join(work, P(1)), 'theorem changed : True := trivial\n'); g(work, ['commit', '-qam', 'edit']); return P(1); });
  const addressed = pr(w, add('please run this'));
  const list = [good, two, merge, second, addRemove, wrongHash, movedEntry, link, ctrl, long, dressed, exists, addressed];
  const { res, dir } = land(w, list);
  assert.equal(why(res, good.pr), 'landed');
  // heads whose parent is not on main are never fetched (red team, 20:13Z)
  for (const e of [two, merge, addRemove]) assert.throws(() => g(w.root, ['--git-dir', dir, 'rev-parse', '--verify', '-q', `refs/land/pr/${e.pr}`]));
  g(w.root, ['--git-dir', dir, 'rev-parse', '--verify', '-q', `refs/land/pr/${good.pr}`]);
  assert.equal(why(res, two.pr), 'the head is not one commit whose parent is on main');
  assert.equal(why(res, merge.pr), 'the head is not one commit whose parent is on main');
  assert.equal(why(res, second.pr), 'the head changes more than one file');
  assert.equal(why(res, addRemove.pr), 'the head is not one commit whose parent is on main');
  assert.equal(why(res, wrongHash.pr), 'the added file is not the listed content');
  assert.match(why(res, moved.pr), /head moved after the check|could not be read/);
  // A message the rules refuse no longer leaves the head out (pnp-red, 30 Nov): its file lands by OUR commit with our
  // fixed message, and the head (with its message) never enters main.
  const ours = (n) => res.find((r) => r.pr === n)?.ours;
  assert.equal(ours(link.pr), 'the commit message holds a link or an address');
  assert.equal(ours(ctrl.pr), 'the commit message is not printable text');
  assert.equal(ours(long.pr), 'the commit message is empty or longer than 200 characters');
  assert.equal(ours(addressed.pr), 'the commit message addresses a reader');
  assert.equal(why(res, dressed.pr), "the commit's author carries a name that is ours or the service's");
  assert.match(why(res, exists.pr), /does not add one plain file|already exists/);
});

test('a path that another entry of the same list already lands is left out', () => {
  const w = world(); const a = pr(w, add()); const b = { ...pr(w, add()), path: a.path, blob: a.blob };
  const { res } = land(w, [a, b]);
  assert.equal(why(res, a.pr), 'landed');
  assert.equal(why(res, b.pr), 'the list names this path or pull request twice');
});

test('a path that main gained after the pull request branched is left out, and the job goes on', () => {
  const w = world(); const e = pr(w, add()); const good = pr(w, add());
  writeFileSync(join(w.work, e.path), 'theorem other : True := trivial\n'); g(w.work, ['add', e.path]); g(w.work, ['commit', '-qm', 'same path by another route']); g(w.work, ['push', '-q', 'origin', 'main']);
  const { res } = land(w, [e, good]);
  assert.equal(why(res, e.pr), 'the path already exists on main');
  assert.equal(why(res, good.pr), 'landed');
});

test('a refusal of another kind (a hook): the line of each entry is printed, one attempt, nothing lands, the job faults at once', () => {
  const w = world(); const e = pr(w, add()); const bad = { ...pr(w, add()), blob: 'f'.repeat(40) };
  const before = g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']);
  writeFileSync(join(w.remote, 'hooks', 'pre-receive'), '#!/bin/sh\nexit 1\n', { mode: 0o755 });
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-'));
  const parentsOf = (sha) => g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  assert.throws(() => run({ dir, remote: w.remote, listJson: JSON.stringify([e, bad]), parentsOf, log: (s) => lines.push(s), waitMs: () => 0 }), /refused by the remote and main did not move/);   // (PUSH-RACE) main still: a FAULT at once
  const text = lines.join('\n');
  assert.match(text, new RegExp(`in the chain #${e.pr}\nleft out #${bad.pr}: the added file is not the listed content\nattempt 1: tip [0-9a-f]{10}: refused, another kind`));
  assert.equal((text.match(/^attempt \d+: tip /gm) || []).length, 1);   // one attempt (its kind line is data beside it)
  assert.doesNotMatch(text, /landed #/);
  assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']), before);
});

test('nothing landable: nothing is pushed, main unchanged', () => {
  const w = world(); const before = g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']);
  const e = { ...pr(w, add()), blob: 'f'.repeat(40) };
  const { main } = land(w, [e]);
  assert.equal(main, before);
});

// A second writer of main (the squash path), driven between our build and our push: main moves, our push is refused by
// git as not a fast-forward ("fetch first"), which is the one refusal that is retried.
const mover = (w, until, also = () => {}) => (attempt) => { if (attempt <= until) { also(attempt); g(w.work, ['checkout', '-q', 'main']); g(w.work, ['pull', '-q', '--ff-only', 'origin', 'main']); writeFileSync(join(w.work, 'README'), `moved ${attempt}\n`); g(w.work, ['commit', '-qam', `moved ${attempt}`]); g(w.work, ['push', '-q', 'origin', 'main']); } };

test('main moved three times under the push: three fast-forward refusals, then it lands; one line per attempt; landed once', () => {
  const w = world(); const e = pr(w, add());
  const { res, text, main } = land(w, [e], undefined, { beforePush: mover(w, 3) });
  assert.equal(why(res, e.pr), 'landed');
  assert.deepEqual(text.match(/^attempt \d+: tip [0-9a-f]{10}: .*$/gm).map((l) => l.replace(/tip [0-9a-f]{10}/, 'tip T')),
    ['attempt 1: tip T: refused, not a fast-forward', 'attempt 2: tip T: refused, not a fast-forward', 'attempt 3: tip T: refused, not a fast-forward', 'attempt 4: tip T: pushed']);
  assert.equal((text.match(/^landed #/gm) || []).length, 1);
  assert.ok(g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', e.head, main]) === '');
  assert.equal(g(w.root, ['--git-dir', w.remote, 'log', '-1', '--format=%s', main]), `Land L-meta-9 (#${e.pr}) by someone`);
});

test('main moving at every try: at most MAX_TRIES attempts, then a FAULT; nothing landed, nothing forced', () => {
  const w = world(); const e = pr(w, add()); let tips = [];
  assert.throws(() => land(w, [e], undefined, { beforePush: mover(w, 99, () => tips.push(g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']))) }), new RegExp(`not a fast-forward( or by the remote while main moved)? ${MAX_TRIES} times`));
  assert.equal(tips.length, MAX_TRIES);
  assert.throws(() => g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', e.head, 'main']));   // the head is not on main
});

test('the time bound stops the retries early', () => {
  const w = world(); const e = pr(w, add());
  assert.throws(() => land(w, [e], undefined, { beforePush: mover(w, 99), totalMs: 0 }), /not a fast-forward( or by the remote while main moved)? 1 times/);
});

test('a path that appears on main between tries is left out on the retry and goes back; the other head lands', () => {
  const w = world(); const e = pr(w, add()); const good = pr(w, add());
  const samePath = () => { g(w.work, ['checkout', '-q', 'main']); g(w.work, ['pull', '-q', '--ff-only', 'origin', 'main']); writeFileSync(join(w.work, e.path), 'theorem other : True := trivial\n'); g(w.work, ['add', e.path]); g(w.work, ['commit', '-qm', 'same path by the squash path']); g(w.work, ['push', '-q', 'origin', 'main']); };
  const { res, text, main } = land(w, [e, good], undefined, { beforePush: (a) => { if (a === 1) samePath(); } });
  assert.equal(why(res, e.pr), 'the path already exists on main');
  assert.equal(why(res, good.pr), 'landed');
  assert.match(text, /attempt 1: tip [0-9a-f]{10}: refused, not a fast-forward\n[\s\S]*left out #\d+: the path already exists on main[\s\S]*attempt 2: tip [0-9a-f]{10}: pushed/);
  assert.notEqual(g(w.root, ['--git-dir', w.remote, 'show', `${main}:${e.path}`]), 'theorem t' + e.pr + ' : True := trivial');
});

// A remote that refuses with a hook: once while main moves under it (another writer), or always with main still.
const hookOnce = (w) => writeFileSync(join(w.remote, 'hooks', 'pre-receive'), `#!/bin/sh\nf="${w.root}/once"\nif [ ! -e "$f" ]; then : > "$f"; unset $(env | sed -n 's/^\\(GIT_[A-Z_]*\\)=.*/\\1/p'); cd "${w.work}" && git checkout -q main && echo moved >> README && git commit -qam moved && git push -q "${w.remote}" main; exit 1; fi\nexit 0\n`, { mode: 0o755 });
const hookAlways = (w) => writeFileSync(join(w.remote, 'hooks', 'pre-receive'), '#!/bin/sh\nexit 1\n', { mode: 0o755 });

test('PUSH-RACE: by DEFAULT (the switch is on) a remote rejection while main moved is retried and lands; main still is a FAULT; the kind is printed as data', () => {
  assert.equal(RETRY_REMOTE_REJECTED_IF_MAIN_MOVED, true);
  const lines = []; const w2 = world(); const e2 = pr(w2, add()); hookOnce(w2);   // main moves between build and push, and the push is refused
  const dir = mkdtempSync(join(w2.root, 'store-')); const parentsOf = (sha) => g(w2.root, ['--git-dir', w2.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  const res = run({ dir, remote: w2.remote, listJson: JSON.stringify([e2]), parentsOf, log: (s) => lines.push(s), waitMs: () => 0 });   // no option: production's defaults
  const text = lines.join('\n');
  assert.match(text, /attempt 1: tip [0-9a-f]{10}: refused, another kind\nattempt 1: the refusal's kind \(data, not acted on\): flag refused, summary \[remote rejected\] \(pre-receive hook declined\)/);
  assert.match(text, /attempt 1: main moved since this attempt's tip[\s\S]*attempt 2: tip [0-9a-f]{10}: pushed/);
  assert.equal(res.find((r) => r.pr === e2.pr)?.landed, true, 'RED on the base: the default was off, so this refusal was a FAULT with nothing landed');
  const w3 = world(); const e3 = pr(w3, add()); hookAlways(w3);
  assert.throws(() => land(w3, [e3]), /refused by the remote and main did not move/, 'main did not move: a FAULT at once, by default');
});

test('the kind filter keeps only plain characters and at most 120 of them', () => {
  const k = pushKind('!\tx:refs/heads/main\t[remote rejected] (bad <b>`ref`</b> $(rm -rf) ' + 'x'.repeat(200) + ')');
  assert.ok(k.length <= 120 && /^[A-Za-z0-9 ()[\].,:-]*$/.test(k) && k.startsWith('flag refused, summary [remote rejected] (bad brefb (rm -rf) xxx'), k);
  assert.equal(pushKind('To x\nDone'), 'no status line for main');
  assert.equal(remoteRejected('!\tx:refs/heads/main\t[remote rejected] (cannot lock ref)'), true);
  assert.equal(remoteRejected('!\tx:refs/heads/main\t[rejected] (fetch first)'), false);
  assert.equal(remoteRejected('remote: [remote rejected] refs/heads/main'), false);
});

test('switch ON: a remote rejection while main moved is retried and lands; with main still it is a FAULT at once', () => {
  const w = world(); const e = pr(w, add()); hookOnce(w);
  const { res, text } = land(w, [e], undefined, { retryRemoteRejected: true });
  assert.equal(why(res, e.pr), 'landed');
  assert.match(text, /attempt 1: [\s\S]*\[remote rejected\][\s\S]*attempt 1: main moved since this attempt's tip[\s\S]*attempt 2: tip [0-9a-f]{10}: pushed/);
  const w2 = world(); const e2 = pr(w2, add()); hookAlways(w2);
  assert.throws(() => land(w2, [e2], undefined, { retryRemoteRejected: true }), /refused by the remote and main did not move/);
});

// A remote whose hook moves main and refuses on EVERY push: each refusal is a remote rejection while main moved.
const hookEvery = (w) => writeFileSync(join(w.remote, 'hooks', 'pre-receive'), `#!/bin/sh\nm="${w.root}/inhook"\nif [ -e "$m" ]; then exit 0; fi\n: > "$m"; unset $(env | sed -n 's/^\\(GIT_[A-Z_]*\\)=.*/\\1/p'); cd "${w.work}" && git checkout -q main && git pull -q --ff-only "${w.remote}" main 2>/dev/null; echo moved >> README && git commit -qam moved && git push -q "${w.remote}" main; rm -f "$m"; exit 1\n`, { mode: 0o755 });

test('switch ON: at most seven retries of a remote rejection, then a FAULT; the kind line on EVERY such refusal', () => {
  assert.equal(MAX_REMOTE_RETRIES, 7);
  const w = world(); const e = pr(w, add()); hookEvery(w);
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-')); const parentsOf = (sha) => g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  assert.throws(() => run({ dir, remote: w.remote, listJson: JSON.stringify([e]), parentsOf, log: (s) => lines.push(s), waitMs: () => 0, retryRemoteRejected: true }), /refused by the remote 8 times while main moved/);
  const text = lines.join('\n');
  assert.equal((text.match(/^attempt \d+: tip [0-9a-f]{10}: refused, another kind$/gm) || []).length, 8);
  assert.equal((text.match(/^attempt \d+: the refusal's kind \(data, not acted on\): flag refused, summary \[remote rejected\]/gm) || []).length, 8);
  assert.doesNotMatch(text, /landed #/);
});

test('switch OFF: the kind line is printed on the one such refusal before the FAULT', () => {
  const w = world(); const e = pr(w, add()); hookEvery(w);
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-')); const parentsOf = (sha) => g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  assert.throws(() => run({ dir, remote: w.remote, listJson: JSON.stringify([e]), parentsOf, log: (s) => lines.push(s), waitMs: () => 0, retryRemoteRejected: false }), /refused, not as a fast-forward/);   // (PUSH-RACE) the off path, asked for by name
  assert.equal((lines.join('\n').match(/the refusal's kind \(data, not acted on\)/g) || []).length, 1);
});

test('the status is read from git porcelain only', () => {
  assert.equal(pushStatus('To x\n=\tabc:refs/heads/main\t[up to date]\nDone'), 'pushed');
  assert.equal(pushStatus('To x\n \tabc:refs/heads/main\t1111..2222\nDone'), 'pushed');
  assert.equal(pushStatus('To x\n!\tabc:refs/heads/main\t[rejected] (fetch first)\nDone'), 'fast-forward');
  assert.equal(pushStatus('To x\n!\tabc:refs/heads/main\t[rejected] (non-fast-forward)\nDone'), 'fast-forward');
  assert.equal(pushStatus('To x\n!\tabc:refs/heads/main\t[remote rejected] (pre-receive hook declined)\nDone'), 'other');
  assert.equal(pushStatus('remote: [rejected] (fetch first) refs/heads/main'), 'other');   // server text is never read as status
  assert.equal(pushStatus(''), 'other');
});

test('a signature block or an extra header is left out; names from the variable are ours too', () => {
  const names = reserved('Founder One');
  const base = 'tree ' + 'a'.repeat(40) + '\nparent ' + 'b'.repeat(40) + '\nauthor A <a@x.y> 1 +0000\ncommitter A <a@x.y> 1 +0000\n';
  assert.throws(() => checkCommitText(base.replace('\nauthor', '\ngpgsig -----BEGIN PGP SIGNATURE-----\nauthor') + '\nmsg\n', names), /signature block/);
  assert.throws(() => checkCommitText(base + 'encoding ISO-8859-1\n\nmsg\n', names), /header other than/);
  assert.throws(() => checkCommitText(base.replace(/A <a@x.y> 1 \+0000\ncommitter/, 'Founder One <f@x.y> 1 +0000\ncommitter') + '\nmsg\n', names), /ours or the service's/);
  checkCommitText(base + '\nProve L-meta-9 by induction on the gate count\n', names);
  assert.throws(() => checkCommitText(base + '\ntwo\nlines\n', names), /more than one line/);
  assert.ok(new LeftOut('x') instanceof Error);
});

test('the service private no-reply address lands; its bare no-reply address and its name are left out', () => {
  const w = world();
  const priv = pr(w, add('Prove a step', { GIT_AUTHOR_EMAIL: '1234567+someone@users.noreply.github.com', GIT_COMMITTER_EMAIL: '1234567+someone@users.noreply.github.com' }));
  const bare = pr(w, add('Prove a step', { GIT_COMMITTER_EMAIL: 'noreply@github.com' }));
  const named = pr(w, add('Prove a step', { GIT_COMMITTER_NAME: 'GitHub' }));
  const look = pr(w, add('Prove a step', { GIT_AUTHOR_EMAIL: 'pequalnp+1@users.noreply.github.com' }));
  const { res } = land(w, [priv, bare, named, look]);
  assert.equal(why(res, priv.pr), 'landed');
  assert.equal(why(res, bare.pr), "the commit's committer carries a name that is ours or the service's");
  assert.equal(why(res, named.pr), "the commit's committer carries a name that is ours or the service's");
  assert.equal(why(res, look.pr), "the commit's author carries a name that is ours or the service's");
});

test('a head that moved after the check (one new commit, same parent) is left out as moved', () => {
  const w = world(); const e = pr(w, add());
  g(w.work, ['checkout', '-q', `b${e.pr}`]); g(w.work, ['commit', '-q', '--amend', '-m', 'Prove a step again']);
  g(w.work, ['push', '-q', '-f', 'origin', `HEAD:refs/pull/${e.pr}/head`]); g(w.work, ['checkout', '-q', 'main']);
  const { res } = land(w, [e]);
  assert.equal(why(res, e.pr), 'the pull request head moved after the check');
  assert.throws(() => g(w.root, ['--git-dir', land(w, [e]).dir, 'rev-parse', '--verify', '-q', `refs/land/pr/${e.pr}`]));
});

test('the file transport is refused without the suite flag', () => {
  const w = world(); const e = pr(w, add());
  process.env.LAND_TEST_FILE_TRANSPORT = '0';
  try { assert.throws(() => land(w, [e])); } finally { process.env.LAND_TEST_FILE_TRANSPORT = '1'; }
});

test('the list itself: shape refused whole', () => {
  const ok = { pr: '5', head: 'a'.repeat(40), step: 'L-meta-9', path: P(5), blob: 'b'.repeat(40), login: 'someone' };
  parseList(JSON.stringify([ok]));
  assert.throws(() => parseList('[]'), /1 to/);
  assert.throws(() => parseList(JSON.stringify(Array(MAX_ENTRIES + 1).fill(ok))), /1 to/);
  assert.throws(() => parseList(JSON.stringify([{ ...ok, extra: 1 }])), /other fields/);
  assert.throws(() => parseList(JSON.stringify([{ ...ok, path: 'README' }])), /allowed outside file/);
  assert.throws(() => parseList(JSON.stringify([{ ...ok, head: 'A'.repeat(40) }])), /40-hex/);
  assert.throws(() => parseList(JSON.stringify([{ ...ok, login: 'x[bot]' }])), /plain account/);
  assert.throws(() => parseList(JSON.stringify([{ ...ok, step: 'L-meta-9; rm' }])), /step id/);
});

// RUN AS A SCRIPT, BY REAL PATH (2026-11-26): through a symlink the script runs (here it stops as a FAULT for want of
// its settings, which shows it ran), and a file of the same name that only imports it is a FAULT, never a silent 0.
{
  const { spawnSync } = await import('node:child_process');
  const { mkdtempSync, symlinkSync, writeFileSync, mkdirSync } = await import('node:fs');
  const { tmpdir } = await import('node:os'); const { join } = await import('node:path');
  const LBP = new URL('./land-by-push.mjs', import.meta.url).pathname;
  const env = { PATH: process.env.PATH, HOME: process.env.HOME };
  test('land-by-push: called through a symlink it runs (a FAULT without its settings, not a silent 0)', () => {
    const d = mkdtempSync(join(tmpdir(), 'lbp-link-')); symlinkSync(LBP, join(d, 'l.mjs'));
    const r = spawnSync(process.execPath, [join(d, 'l.mjs')], { encoding: 'utf8', env });
    assert.equal(r.status, 3, r.stdout + r.stderr); assert.match(r.stdout, /^FAULT: /); assert.doesNotMatch(r.stdout, /LAND OK/);
  });
  test('land-by-push: a file of its name that does not reach main is a FAULT, exit 3', () => {
    const d = mkdtempSync(join(tmpdir(), 'lbp-skip-')); mkdirSync(join(d, 'w'));
    writeFileSync(join(d, 'w', 'land-by-push.mjs'), `import ${JSON.stringify(LBP)};\n`);
    const r = spawnSync(process.execPath, [join(d, 'w', 'land-by-push.mjs')], { encoding: 'utf8', env });
    assert.equal(r.status, 3); assert.match(r.stdout, /^FAULT: land-by-push was started but did not run/);
  });
}

// ---- VALUE FILES (the value batch route): the path rule in land-by-push.mjs itself ----
const E0 = { pr: '5', head: 'a'.repeat(40), step: 'L-meta-9', blob: 'b'.repeat(40), login: 'someone' };
const okPath = (path, step = 'L-meta-9') => parseList(JSON.stringify([{ ...E0, step, path }]));
test('value path rule: an L_ path, an R_ path and a V_ path are accepted', () => {
  assert.equal(okPath('lean/PEqualNP/Outside/L_meta_9.lean').length, 1);
  assert.equal(okPath('lean/PEqualNP/Outside/R_meta_9_3.lean').length, 1);
  assert.equal(okPath('lean/PEqualNP/Outside/V_meta_9__k6.lean').length, 1);
  assert.equal(okPath('lean/PEqualNP/Outside/V_meta_9__k0.lean').length, 1);
  assert.equal(okPath('lean/PEqualNP/Outside/V_meta_9__k1234.lean').length, 1);
});
test('value path rule: a V_ path with a bad k, a bad name, another folder or another step is refused', () => {
  for (const bad of ['V_meta_9__k06', 'V_meta_9__k', 'V_meta_9__k12345', 'V_meta_9__k-1', 'V_meta_9__k1a', 'V_meta_9_k6', 'V_meta_9__k6__k7', 'V_Meta_9__k6', 'V_meta__k6', 'V_meta_12345678__k6'])
    assert.throws(() => okPath(`lean/PEqualNP/Outside/${bad}.lean`, 'L-meta-9'), /not an allowed outside file/, bad);
  for (const bad of ['lean/PEqualNP/Outside/sub/V_meta_9__k6.lean', 'lean/PEqualNP/V_meta_9__k6.lean', 'lean/PEqualNP/Outside/V_meta_9__k6.lean.x', '../lean/PEqualNP/Outside/V_meta_9__k6.lean', '/lean/PEqualNP/Outside/V_meta_9__k6.lean', 'lean/PEqualNP/Outside/V_meta_9__k6.leanx', 'lean/PEqualNP/Defs/V_meta_9__k6.lean', 'lean/PEqualNP/Outside/X_meta_9.lean', 'lean/PEqualNP/Outside/V_meta_9__k6.lean\n'])
    assert.throws(() => okPath(bad), /not an allowed outside file/, bad);
  assert.throws(() => okPath('lean/PEqualNP/Outside/V_meta_9__k6.lean', 'L-meta-8'), /not of its step/);
  assert.throws(() => okPath(7), /not an allowed outside file/);
});
test('value path rule: a V_ file lands through the whole chain (one added plain file, our merge)', () => {
  const w = world();
  const V = 'lean/PEqualNP/Outside/V_meta_9__k6.lean';
  const e = pr(w, (work) => { writeFileSync(join(work, V), 'theorem v : True := trivial\n'); g(work, ['add', V]); g(work, ['commit', '-q', '-m', 'Value six']); return V; }, { step: 'L-meta-9' });
  const { res, main } = land(w, [e]);
  assert.equal(why(res, e.pr), 'landed');
  assert.ok(g(w.root, ['--git-dir', w.remote, 'ls-tree', '-r', '--name-only', main]).includes(V));
});
test('value path rule: a V_ file with a second file in its head is left out', () => {
  const w = world();
  const V = 'lean/PEqualNP/Outside/V_meta_9__k6.lean';
  const e = pr(w, (work, n) => { writeFileSync(join(work, V), 'theorem v : True := trivial\n'); writeFileSync(join(work, P(n)), 'x\n'); g(work, ['add', '-A']); g(work, ['commit', '-q', '-m', 'Value six']); return V; }, { step: 'L-meta-9' });
  const { res } = land(w, [e]);
  assert.match(why(res, e.pr), /changes more than one file/);
});

// ---- THE DRAIN (30 Nov, R-187/R-194): up to 500 entries in one run, the list compressed into the one input, and the
// heads read in batches (one ls-remote, chunked fetches, parents read once per sha) so 500 fit inside the job ----
const LBP_MOD = await import('./land-by-push.mjs');
const { gzipSync } = await import('node:zlib');
const { readFileSync } = await import('node:fs');
const { randomBytes } = await import('node:crypto');
const gz = (list) => 'gz:' + gzipSync(JSON.stringify(list), { level: 9 }).toString('base64');
const entry = (i, login = 'someone') => ({ pr: String(1000 + i), head: randomBytes(20).toString('hex'), step: `L-meta-${90000 + i}`, path: P(90000 + i), blob: randomBytes(20).toString('hex'), login });

test('drain: the limit is 500 entries; 501 is refused whole', () => {
  assert.equal(MAX_ENTRIES, 500);
  const list = Array.from({ length: 500 }, (_, i) => entry(i));
  assert.equal(parseList(JSON.stringify(list)).length, 500);
  assert.throws(() => parseList(JSON.stringify(list.concat([entry(500)]))), /1 to 500/);
});

test('drain: a gz list of 500 entries fits the 65,535-character input even with 500 distinct 39-character logins, and parses to the same list', () => {
  const list = Array.from({ length: 500 }, (_, i) => entry(i, 'a' + randomBytes(19).toString('hex')));
  const text = gz(list);
  assert.ok(text.length <= LBP_MOD.MAX_LIST_CHARS && LBP_MOD.MAX_LIST_CHARS === 65535, String(text.length));
  assert.deepEqual(parseList(text), parseList(JSON.stringify(list)));
});

test('drain: a gz list that is not plain base64, not gzip, or decodes past the cap is refused whole', () => {
  assert.throws(() => parseList('gz:not base64!'), /not plain base64/);
  assert.throws(() => parseList('gz:' + Buffer.from('plain text').toString('base64')), /does not decompress/);
  const bomb = 'gz:' + gzipSync(Buffer.alloc(LBP_MOD.MAX_DECODED_BYTES + 1, 0x20)).toString('base64');
  assert.throws(() => parseList(bomb), /does not decompress/);
});

test('drain: the workflow takes a list up to the input cap and says 500', () => {
  const yml = readFileSync(new URL('../workflows/land-by-push.yml', import.meta.url), 'utf8');
  assert.match(yml, /\[ "\$\{#LAND_LIST\}" -le 65535 \]/);
  assert.doesNotMatch(yml, /-le 40000/);
  assert.match(yml, /1 to 500 entries/);
});

test('drain: forty heads from a gz list land in one push; parents are read in one batch, once per sha across a retry', () => {
  const w = world(); const list = Array.from({ length: 40 }, () => pr(w, add()));
  const bad = { ...pr(w, add()), blob: 'f'.repeat(40) };
  const notMain = pr(w, (work, n) => { add('first')(work, n); writeFileSync(join(work, P(n)), 'x\n'); g(work, ['commit', '-qam', 'second']); return P(n); });
  const calls = [];
  const parentsOfMany = (shas) => { calls.push(shas.length); return Object.fromEntries(shas.map((s) => [s, g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', s]).split(' ').slice(1)])); };
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-'));
  const all = list.concat([bad, notMain]);
  const res = run({ dir, remote: w.remote, listJson: gz(all), parentsOf: () => { throw new Error('the batch reader must be used'); }, parentsOfMany, log: (s) => lines.push(s), waitMs: () => 0, beforePush: mover(w, 1) });
  assert.deepEqual(calls, [42]);   // one batch, and the retry read no parent again
  for (const e of list) assert.equal(why(res, e.pr), 'landed');
  assert.equal(why(res, bad.pr), 'the added file is not the listed content');
  assert.equal(why(res, notMain.pr), 'the head is not one commit whose parent is on main');
  assert.deepEqual(res.map((r) => r.pr), all.map((e) => e.pr));   // the list's order
  assert.match(lines.join('\n'), /attempt 1: tip [0-9a-f]{10}: refused, not a fast-forward[\s\S]*attempt 2: tip [0-9a-f]{10}: pushed/);
  const main = g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']);
  assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-list', '--count', '--merges', main]), '40');
});

test('drain: the heads are read with one ls-remote per attempt and chunked fetches, not one call per head', () => {
  const w = world(); const list = Array.from({ length: 30 }, () => pr(w, add()));
  const dir = mkdtempSync(join(w.root, 'store-')); const trace = join(w.root, 'trace');
  const parentsOf = (sha) => g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  process.env.GIT_TRACE = trace;
  try { run({ dir, remote: w.remote, listJson: JSON.stringify(list), parentsOf, log: () => {}, waitMs: () => 0 }); } finally { delete process.env.GIT_TRACE; }
  const t = readFileSync(trace, 'utf8');
  assert.equal((t.match(/trace: built-in: git ls-remote /g) || []).length, 1);
  const fetches = (t.match(/trace: built-in: git fetch .*refs\/land\/pr\//g) || []).length;
  assert.ok(fetches >= 1 && fetches <= Math.ceil(30 / LBP_MOD.FETCH_CHUNK), String(fetches));
});

// OUR COMMIT FOR A MESSAGE THE RULES REFUSE (pnp-red, 30 Nov: NO to landing the outsider's multi-line body, YES to a fixed
// generated message). The file lands by a one-parent commit of ours; the head is not in main, so the pull request stays
// open and the caller closes it; nothing of the outsider's message reaches main.
const OUTSIDE_LINE = 'Co-authored-by: Someone Else <x@y.z>';
test('ours: a multi-line message head lands by our one-parent commit; its message never reaches main', () => {
  const w = world(); const before = g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']);
  const e = pr(w, add(`Prove a step\n\n${OUTSIDE_LINE}\n[skip ci]`));
  const { res, text, main } = land(w, [e]);
  assert.deepEqual(res, [{ pr: e.pr, landed: true, ours: 'the commit message is more than one line' }]);
  assert.equal(g(w.root, ['--git-dir', w.remote, 'log', '-1', '--format=%P|%s|%b|%an|%cn', main]), `${before}|Land L-meta-9 (#${e.pr}) by someone||pequalnp|pequalnp`);
  assert.throws(() => g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', e.head, main]));
  assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-parse', `${main}:${e.path}`]), e.blob);
  assert.doesNotMatch(g(w.root, ['--git-dir', w.remote, 'log', '--format=%B', main]), /Co-authored-by|skip ci/);
  assert.match(text, new RegExp(`^in the chain #${e.pr} by our commit$`, 'm'));
  assert.match(text, new RegExp(`^landed #${e.pr} by our commit: its pull request stays open$`, 'm'));
});

test('ours: merge, ours, merge in one push, in the list order; the tree check covers all three', () => {
  const w = world(); const a = pr(w, add()), b = pr(w, add('two\nlines')), c = pr(w, add());
  const { res, main } = land(w, [a, b, c]);
  assert.deepEqual(res.map((r) => [r.landed, r.ours ?? null]), [[true, null], [true, 'the commit message is more than one line'], [true, null]]);
  assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-list', '--count', '--merges', main]), '2');
  assert.equal(g(w.root, ['--git-dir', w.remote, 'log', '-3', '--format=%s', main]), [c, b, a].map((e) => `Land L-meta-9 (#${e.pr}) by someone`).join('\n'));
  for (const e of [a, b, c]) assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-parse', `${main}:${e.path}`]), e.blob);
});

test('ours: every other rule still holds for a multi-line head (a second file, a signature-free dressed author)', () => {
  const w = world();
  const second = pr(w, (work, n) => { writeFileSync(join(work, 'extra.txt'), 'x\n'); g(work, ['add', 'extra.txt']); return add('a\nb')(work, n); });
  const dressed = pr(w, add('a\nb', { GIT_AUTHOR_NAME: 'pequalnp bot' }));
  const { res } = land(w, [second, dressed]);
  assert.equal(why(res, second.pr), 'the head changes more than one file');
  assert.equal(why(res, dressed.pr), "the commit's author carries a name that is ours or the service's");
});

// THE LIGHT FETCH OF MAIN (30 Nov, the drain): main comes without file contents (blob:none); a head brings its own file.
test('light: the store holds no file of main, only the landed heads\' files, and no lazy read happens', () => {
  const w = world();
  for (let i = 0; i < 30; i++) writeFileSync(join(w.work, P(5000 + i)), `theorem m${i} : True := trivial\n`);
  g(w.work, ['add', '-A']); g(w.work, ['commit', '-qm', 'thirty on main']); g(w.work, ['push', '-q', 'origin', 'main']);
  const a = pr(w, add()), b = pr(w, add('x\ny'));
  const { res, dir } = land(w, [a, b]);
  assert.deepEqual(res.map((r) => r.landed), [true, true]);
  const blobs = g(w.root, ['--git-dir', dir, 'cat-file', '--batch-all-objects', '--batch-check=%(objecttype) %(objectname)']).split('\n').filter((l) => l.startsWith('blob ')).map((l) => l.slice(5)).sort();
  assert.deepEqual(blobs, [a.blob, b.blob].sort());
});

test('light: a path main already has is still found without its file in the store', () => {
  const w = world(); const e = pr(w, add());
  writeFileSync(join(w.work, e.path), 'theorem other : True := trivial\n'); g(w.work, ['add', e.path]); g(w.work, ['commit', '-qm', 'same path']); g(w.work, ['push', '-q', 'origin', 'main']);
  const m = pr(w, add('a\nb')); writeFileSync(join(w.work, m.path), 'theorem o2 : True := trivial\n'); g(w.work, ['add', m.path]); g(w.work, ['commit', '-qm', 'same path 2']); g(w.work, ['push', '-q', 'origin', 'main']);
  const { res, dir } = land(w, [e, m]);
  assert.equal(why(res, e.pr), 'the path already exists on main');
  assert.equal(why(res, m.pr), 'the path already exists on main');
  assert.equal(g(w.root, ['--git-dir', dir, 'config', 'extensions.partialClone']), 'origin');
});

// ONE TREE (30 Nov, ONETREE, for the red team): every landed file is added to main's tree in ONE write, so a rebuild on a
// moved main costs seconds, not one merge-tree per head. 'octopus' (the default): ONE merge commit, parents [main, every
// merged head]. 'chain' is the fallback. Every per-head rule is the same in both shapes.
const SHAPED = ['octopus'];
const unit = (e) => ({ ...e, step: `L-meta-${e.pr}` });   // one step per entry: the octopus leaves a later entry of one step out
const mixed = (w) => {
  const a = unit(pr(w, add())), o = unit(pr(w, add('two\nlines'))), b = unit(pr(w, add()));
  const bad = { ...unit(pr(w, add())), blob: 'f'.repeat(40) };
  const dressed = unit(pr(w, add('Prove a step', { GIT_AUTHOR_NAME: 'pequalnp bot' })));
  const second = unit(pr(w, (work, n) => { writeFileSync(join(work, 'extra.txt'), 'x\n'); g(work, ['add', 'extra.txt']); return add()(work, n); }));
  const notMain = unit(pr(w, (work, n) => { add('first')(work, n); writeFileSync(join(work, P(n)), 'x\n'); g(work, ['commit', '-qam', 'second']); return P(n); }));
  const moved = unit(pr(w, add())); const movedEntry = { ...moved, head: 'e'.repeat(40) };
  const c = unit(pr(w, add()));
  return { merged: [a, b, c], ours: [o], list: [a, o, b, bad, dressed, second, notMain, movedEntry, c], second, movedEntry };
};
const rg = (w, args) => g(w.root, ['--git-dir', w.remote, ...args]);
const fileLine = (e) => `:000000 100644 ${'0'.repeat(40)} ${e.blob} A\t${e.path}`;
const octo = (w, list, opts = {}) => land(w, list, undefined, { shape: 'octopus', ...opts });

test('onetree: the shape is a constant, octopus by default (chain the fallback); an unknown shape is refused', () => {
  assert.equal(LBP_MOD.SHAPE, 'octopus');
  assert.deepEqual(LBP_MOD.SHAPES, ['octopus', 'chain', 'blobs']);   // (BATCH-FROM-BLOBS) 'blobs' only by LAND_SHAPE, never the default
  const w = world(); const before = rg(w, ['rev-parse', 'main']); const a = unit(pr(w, add())), b = unit(pr(w, add()));
  const dir = mkdtempSync(join(w.root, 'store-'));
  const parentsOf = (sha) => rg(w, ['rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  runAny({ dir, remote: w.remote, listJson: JSON.stringify([a, b]), parentsOf, log: () => {}, waitMs: () => 0 });   // no shape given
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', 'main']).split(' ').slice(1), [before, a.head, b.head]);
  assert.throws(() => land(w, [unit(pr(w, add()))], undefined, { shape: 'squash' }), /no such shape/);
});

test('octopus: every per-head reason is the chain\'s (a second file left out, a moved head left out, the rest land)', () => {
  const byShape = {}; let m;
  for (const shape of ['chain', ...SHAPED]) { const w = world(); m = mixed(w); byShape[shape] = land(w, m.list, undefined, { shape }).res; }
  for (const shape of SHAPED) assert.deepEqual(byShape[shape], byShape.chain, shape);
  assert.deepEqual(byShape.octopus.map((r) => r.landed), [true, true, true, false, false, false, false, false, true]);
  assert.equal(why(byShape.octopus, m.second.pr), 'the head changes more than one file');
  assert.match(why(byShape.octopus, m.movedEntry.pr), /head moved after the check|could not be read/);
});

test('octopus: one octopus over our one-parent commit; every merged head a parent and on main; a message-refused head NOT a parent, its file lands, its PR stays open; the tree diff is exactly the files', () => {
  const w = world(); const before = rg(w, ['rev-parse', 'main']); const { merged, ours, list } = mixed(w);
  const { res, text, main } = octo(w, list);
  assert.equal(rg(w, ['rev-list', '--count', '--first-parent', `${before}..${main}`]), '2');
  const mine = rg(w, ['rev-parse', `${main}^1`]);
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', mine]).split(' ').slice(1), [before]);
  assert.deepEqual(rg(w, ['diff-tree', '-r', '--no-renames', '--raw', '--full-index', before, mine]).split('\n'), ours.map(fileLine));
  assert.equal(rg(w, ['log', '-1', '--format=%an|%cn|%s', mine]), ours.length === 1 ? `pequalnp|pequalnp|Land ${ours[0].step} (#${ours[0].pr}) by ${ours[0].login}` : `pequalnp|pequalnp|Land ${ours.length} proofs by our commit`);
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', main]).split(' ').slice(1), [mine, ...merged.map((e) => e.head)]);
  for (const e of merged) rg(w, ['merge-base', '--is-ancestor', e.head, main]);
  for (const e of ours) assert.throws(() => rg(w, ['merge-base', '--is-ancestor', e.head, main]));
  assert.deepEqual(rg(w, ['diff-tree', '-r', '--no-renames', '--raw', '--full-index', before, main]).split('\n').sort(), [...merged, ...ours].map(fileLine).sort());
  assert.equal(rg(w, ['log', '-1', '--format=%an|%cn|%s', main]), `pequalnp|pequalnp|Land ${merged.length} proofs`);
  assert.doesNotMatch(rg(w, ['log', `${before}..${main}`, '--first-parent', '--format=%B']), /two|lines|Prove/);   // nothing of a head's message
  assert.deepEqual(res.find((r) => r.pr === ours[0].pr), { pr: ours[0].pr, landed: true, ours: 'the commit message is more than one line' });
  assert.match(text, new RegExp(`^landed #${ours[0].pr} by our commit: its pull request stays open$`, 'm'));
});

test('octopus: two heads on one path are BOTH left out; one pull request named twice is BOTH left out; the others land', () => {
  const w = world(); const a = unit(pr(w, add())), good = unit(pr(w, add()));
  const samePath = { ...unit(pr(w, add())), path: a.path, blob: a.blob };
  const p = unit(pr(w, add())); const pAgain = { ...p, step: 'L-meta-77' };
  const { res, main } = octo(w, [a, samePath, good, p, pAgain]);
  assert.deepEqual(res.map((r) => why(res, r.pr) && r.landed), [false, false, true, false, false]);
  for (const r of [a, samePath, p]) assert.equal(why(res, r.pr), 'the list names this path or pull request twice');
  assert.equal(rg(w, ['ls-tree', '--name-only', main, '--', a.path]), '');
  rg(w, ['merge-base', '--is-ancestor', good.head, main]);
});

test('octopus: one step at two paths is BOTH left out, value files of one step (different k) too (ogchecker-1 case 2); a lone step lands', () => {
  const w = world(); const first = pr(w, add(), { step: 'L-meta-50' }), later = pr(w, add(), { step: 'L-meta-50' });
  const V = (k) => (work) => { const f = `lean/PEqualNP/Outside/V_meta_9__k${k}.lean`; writeFileSync(join(work, f), `theorem v${k} : True := trivial\n`); g(work, ['add', f]); g(work, ['commit', '-q', '-m', `Value ${k}`]); return f; };
  const v1 = pr(w, V(1)), v2 = pr(w, V(2));
  const lone = pr(w, add(), { step: 'L-meta-51' });
  const { res } = octo(w, [first, later, v1, v2, lone]);
  for (const e of [first, later, v1, v2]) assert.equal(why(res, e.pr), 'the list names this step twice');
  assert.equal(why(res, lone.pr), 'landed');
});

test('octopus: a refused push (a hook): nothing lands, nothing is reported landed, main unchanged', () => {
  const w = world(); const e = unit(pr(w, add())); const o = unit(pr(w, add('a\nb')));
  const before = rg(w, ['rev-parse', 'main']); hookAlways(w);
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-'));
  const parentsOf = (sha) => rg(w, ['rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  assert.throws(() => runAny({ dir, remote: w.remote, listJson: JSON.stringify([e, o]), parentsOf, log: (s) => lines.push(s), waitMs: () => 0, shape: 'octopus' }), /refused by the remote and main did not move/);   // (PUSH-RACE) main still: a FAULT at once
  assert.doesNotMatch(lines.join('\n'), /^landed #/m);
  assert.match(lines.join('\n'), new RegExp(`^in the chain #${e.pr}$`, 'm'));
  assert.equal(rg(w, ['rev-parse', 'main']), before);
});

for (const shape of SHAPED) test(`${shape}: a rebuild on a moved main fetches no head again; a path main gained meanwhile is left out; the tree diff is exactly the files`, () => {
  const w = world(); const list = Array.from({ length: 30 }, () => unit(pr(w, add())));
  const e = list[7];
  const samePath = () => { g(w.work, ['checkout', '-q', 'main']); g(w.work, ['pull', '-q', '--ff-only', 'origin', 'main']); writeFileSync(join(w.work, e.path), 'theorem other : True := trivial\n'); g(w.work, ['add', e.path]); g(w.work, ['commit', '-qm', 'same path by the squash path']); g(w.work, ['push', '-q', 'origin', 'main']); };
  const trace = join(w.root, 'trace'); process.env.GIT_TRACE = trace;
  let out;
  try { out = land(w, list, undefined, { shape, beforePush: (a) => { if (a === 1) samePath(); } }); } finally { delete process.env.GIT_TRACE; }
  const t = readFileSync(trace, 'utf8');
  assert.equal((t.match(/trace: built-in: git ls-remote /g) || []).length, 2);   // each attempt still reads every pull request head
  assert.equal((t.match(/trace: built-in: git fetch .*refs\/land\/pr\//g) || []).length, Math.ceil(30 / LBP_MOD.FETCH_CHUNK));   // attempt 1 only
  assert.equal((t.match(/trace: built-in: git merge-tree /g) || []).length, 0);
  assert.match(out.text, /attempt 1: tip [0-9a-f]{10}: refused, not a fast-forward[\s\S]*attempt 2: tip [0-9a-f]{10}: pushed/);
  assert.equal(why(out.res, e.pr), 'the path already exists on main');
  const rest = list.filter((x) => x !== e);
  for (const x of rest) assert.equal(why(out.res, x.pr), 'landed');
  const moved = rg(w, ['rev-parse', `${out.main}^1`]);
  assert.equal(rg(w, ['log', '-1', '--format=%s', moved]), 'same path by the squash path');
  assert.deepEqual(rg(w, ['diff-tree', '-r', '--no-renames', '--raw', '--full-index', moved, out.main]).split('\n').sort(), rest.map(fileLine).sort());
});

// ---- OPTION (a) (redteam-1's refusal of 6b0dcab2) and pnp-red's conditions (a) and (c), production defaults ----
const ENTRY_RE = /^(landed|in the chain|left out) #([1-9][0-9]{0,6})(?:: (.{1,200}))?$/;   // the live driver's ENTRY, full match
const prod = (w, list, opts = {}) => {
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-'));
  const parentsOf = (sha) => g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', sha]).split(' ').slice(1);
  const res = runAny({ dir, remote: w.remote, listJson: JSON.stringify(list), parentsOf, log: (s) => lines.push(...s.split('\n')), waitMs: () => 0, ...opts });
  return { res, lines, main: g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']) };
};
let optN = 81000;
const stepOf = (w, make = add()) => pr(w, make, { step: `L-meta-${++optN}` });
test('option a: OUR_COMMIT is off; a message-refused head is LEFT OUT with its message reason; every entry line is the driver grammar', () => {
  assert.equal(OUR_COMMIT, false);
  const w = world(); const before = g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']);
  const goods = [stepOf(w), stepOf(w), stepOf(w)];
  const multi = stepOf(w, add('Prove a step\n\nCo-authored-by: X <x@y.z>'));
  const { res, lines, main } = prod(w, [goods[0], multi, goods[1], goods[2]]);
  assert.deepEqual(res.find((r) => r.pr === multi.pr), { pr: multi.pr, landed: false, why: 'the commit message is more than one line' });
  for (const e of goods) assert.equal(why(res, e.pr), 'landed');
  const entry = lines.filter((l) => /^(landed|in the chain|left out) /.test(l));
  for (const l of entry) { const m = ENTRY_RE.exec(l); assert.ok(m, `not the driver grammar: ${l}`); assert.equal(m[1] === 'left out', Boolean(m[3]), l); }
  assert.equal(entry.filter((l) => l.startsWith('in the chain')).length, 3);
  assert.equal(entry.filter((l) => l.startsWith('landed')).length, 3);
  assert.deepEqual(entry.filter((l) => l.startsWith('left out')), [`left out #${multi.pr}: the commit message is more than one line`]);
  assert.ok(lines.includes('pushed: these heads are on main'));
  assert.equal(g(w.root, ['--git-dir', w.remote, 'ls-tree', '--name-only', main, '--', multi.path]), '');
  assert.throws(() => g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', multi.head, main]));
  assert.deepEqual(g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', main]).split(' ').slice(1), [before, ...goods.map((e) => e.head)]);
});
test('option a: ourCommit: true is honoured only in the suite (file transport); production cannot turn it on by argument alone', () => {
  const w = world(); const multi = stepOf(w, add('a\nb'));
  process.env.LAND_TEST_FILE_TRANSPORT = '1';
  assert.equal(prod(w, [multi], { ourCommit: true }).res[0].ours, 'the commit message is more than one line');
});
test('the switch: LAND_OUR_COMMIT exactly 1 turns the our-commit path on in production; unset, 0 or true leave it off', () => {
  const saved = process.env.LAND_OUR_COMMIT;
  try {
    for (const v of [undefined, '0', 'true', ' 1', '']) {
      if (v === undefined) delete process.env.LAND_OUR_COMMIT; else process.env.LAND_OUR_COMMIT = v;
      const w = world(); const good = stepOf(w); const multi = stepOf(w, add('Prove a step\n\nCo-authored-by: X <x@y.z>'));
      const { res, main } = prod(w, [good, multi]);
      assert.equal(why(res, multi.pr), 'the commit message is more than one line', `value ${JSON.stringify(v)}`);
      assert.equal(g(w.root, ['--git-dir', w.remote, 'ls-tree', '--name-only', main, '--', multi.path]), '');
      assert.equal(why(res, good.pr), 'landed');
    }
    process.env.LAND_OUR_COMMIT = '1';
    const w = world(); const before = g(w.root, ['--git-dir', w.remote, 'rev-parse', 'main']);
    const good = stepOf(w); const multi = stepOf(w, add('Prove a step\n\nCo-authored-by: X <x@y.z>'));
    const { res, lines, main } = prod(w, [good, multi]);
    assert.equal(res.find((r) => r.pr === multi.pr).ours, 'the commit message is more than one line');
    assert.ok(lines.includes(`in the chain #${multi.pr} by our commit`), lines.join('\n'));
    assert.ok(lines.includes(`landed #${multi.pr} by our commit: its pull request stays open`), lines.join('\n'));
    assert.ok(lines.includes(`landed #${good.pr}`));
    assert.notEqual(g(w.root, ['--git-dir', w.remote, 'ls-tree', '--name-only', main, '--', multi.path]), '');
    assert.throws(() => g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', multi.head, main]));
    assert.ok(g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', good.head, main]) === '');
    assert.ok(g(w.root, ['--git-dir', w.remote, 'merge-base', '--is-ancestor', before, main]) === '');
  } finally { if (saved === undefined) delete process.env.LAND_OUR_COMMIT; else process.env.LAND_OUR_COMMIT = saved; }
});
test('the switch: the workflow passes LAND_OUR_COMMIT from the repository variable to the landing step only', () => {
  const yml = readFileSync(new URL('../workflows/land-by-push.yml', import.meta.url), 'utf8');
  assert.equal((yml.match(/LAND_OUR_COMMIT:/g) || []).length, 1);
  assert.match(yml, /\n          LAND_OUR_COMMIT: \$\{\{ vars\.LAND_OUR_COMMIT \}\}\n/);
  const step = yml.split('      - name: ').find((s) => s.startsWith('Land the heads of the one allowed shape'));
  assert.ok(step && step.includes('LAND_OUR_COMMIT: ${{ vars.LAND_OUR_COMMIT }}'));
});
test('condition c: a folder on main at an entry path, or an entry under another entry path, leaves THAT entry out; the batch lands', () => {
  const w = world();
  const e = stepOf(w), good = stepOf(w);
  writeFileSync(join(w.work, 'README'), 'x\n');
  mkdirSync(join(w.work, e.path), { recursive: true }); writeFileSync(join(w.work, e.path, 'inner'), 'x\n');
  g(w.work, ['add', '-A']); g(w.work, ['commit', '-qm', 'a folder named like a proof file']); g(w.work, ['push', '-q', 'origin', 'main']);
  const { res } = prod(w, [e, good]);
  assert.equal(res.find((r) => r.pr === e.pr).landed, false);
  assert.match(why(res, e.pr), /the path already exists on main|clashes/);
  assert.equal(why(res, good.pr), 'landed');
});
test('CAP-300: the cap is 300 heads a push, and the workflow still takes a list of up to 500 entries', () => {
  assert.equal(MAX_PARENTS, 300);
  const yml = readFileSync(new URL('../workflows/land-by-push.yml', import.meta.url), 'utf8');
  assert.match(yml, /1 to 500 entries/);
});
test(`condition a: at most MAX_PARENTS (${MAX_PARENTS}) heads land in one push; the rest are left out and go back`, () => {
  const w = world(); const list = Array.from({ length: MAX_PARENTS + 2 }, () => stepOf(w));
  const { res, lines, main } = prod(w, list);
  assert.equal(res.filter((r) => r.landed).length, MAX_PARENTS);
  for (const r of res.slice(MAX_PARENTS)) assert.equal(r.why, `the batch is full: at most ${MAX_PARENTS} heads land in one push`);
  assert.equal(g(w.root, ['--git-dir', w.remote, 'rev-list', '--parents', '-n', '1', main]).split(' ').length, MAX_PARENTS + 2);
  for (const l of lines.filter((x) => /^(landed|in the chain|left out) /.test(x))) assert.ok(ENTRY_RE.test(l), l);
});

// MAIN AS COMMITS ONLY (30 Nov, LAND-FAST): the first fetch of main brings every commit and no tree; the store then holds
// the tree of the tip and of each fetched head's parent, and of no other commit of main. Every result is as before.
test('land-fast: main comes as commits only; the store holds the tip tree and each parent tree, no other tree of main; an old-parent head still lands', () => {
  const w = world(); const treeOf = (c) => rg(w, ['rev-parse', `${c}^{tree}`]);
  const bump = (t) => { g(w.work, ['checkout', '-q', 'main']); writeFileSync(join(w.work, 'README'), `${t}\n`); g(w.work, ['commit', '-qam', t]); g(w.work, ['push', '-q', 'origin', 'main']); return g(w.work, ['rev-parse', 'HEAD']); };
  const c0 = g(w.work, ['rev-parse', 'main']);
  const c1 = bump('one'); const old = unit(pr(w, add()));          // its parent is c1, two commits behind the tip
  const c2 = bump('two'); const c3 = bump('three'); const fresh = unit(pr(w, add()));   // its parent is the tip
  const trace = join(w.root, 'trace'); process.env.GIT_TRACE = trace;
  let out;
  try { out = octo(w, [old, fresh], { beforePush: () => { delete process.env.GIT_TRACE; } }); } finally { delete process.env.GIT_TRACE; }
  assert.deepEqual(out.res, [{ pr: old.pr, landed: true }, { pr: fresh.pr, landed: true }]);
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', out.main]).split(' ').slice(1), [c3, old.head, fresh.head]);
  const t = readFileSync(trace, 'utf8');
  assert.equal((t.match(/trace: built-in: git fetch .*--filter=tree:0 .*refs\/heads\/main:refs\/land\/main/g) || []).length, 1);
  assert.equal((t.match(/trace: built-in: git fetch .*--filter=blob:none .*refs\/heads\/main/g) || []).length, 0);
  const has = (o) => { try { g(w.root, ['--git-dir', out.dir, 'cat-file', '-e', o], { GIT_NO_LAZY_FETCH: '1' }); return true; } catch { return false; } };
  for (const c of [c0, c1, c2, c3]) assert.equal(has(c), true);                       // every commit of main: ancestry is whole
  assert.deepEqual([c0, c1, c2, c3].map((c) => has(treeOf(c))), [false, true, false, true]);
  assert.equal(rg(w, ['rev-parse', `${out.main}:${old.path}`]), old.blob);
  assert.equal(rg(w, ['rev-parse', `${out.main}:${fresh.path}`]), fresh.blob);
});

// LAND-TIMES: the run reports its phases on STDERR, never on STDOUT (the driver reads STDOUT only).
test('land-times: phases go to stderr with seconds; stdout lines are unchanged', () => {
  const w = world(); const a = unit(pr(w, add())), b = unit(pr(w, add()));
  const errs = []; const orig = process.stderr.write.bind(process.stderr);
  process.stderr.write = (chunk, ...rest) => { errs.push(String(chunk)); return true; };
  let out; try { out = octo(w, [a, b]); } finally { process.stderr.write = orig; }
  assert.deepEqual(out.res, [{ pr: a.pr, landed: true }, { pr: b.pr, landed: true }]);
  const t = errs.join('');
  for (const re of [/^time [0-9]+\.[0-9] s: run: 2 entries, shape octopus$/m, /^time [0-9]+\.[0-9] s: main fetched as commits/m, /^time [0-9]+\.[0-9] s: attempt 1: parents read$/m,
    /^time [0-9]+\.[0-9] s: 2 heads to fetch in 1 chunks/m, /^time [0-9]+\.[0-9] s: chunk 1: 2 heads in one call$/m, /^time [0-9]+\.[0-9] s: attempt 1: built and checked$/m, /^time [0-9]+\.[0-9] s: attempt 1: push answered$/m]) assert.match(t, re);
  assert.doesNotMatch(out.text, /^time /m);
});
