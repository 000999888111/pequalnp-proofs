// CONTAIN (1 Dec, drain-eng): the 'contain' shape on local repositories. The host (GraphQL and the five git data calls) is a fake
// answering from the local bare "remote" with real git plumbing (read-tree/update-index/write-tree, commit-tree, update-ref with the
// old-sha check), so the suite runs offline. node --test .github/scripts/land-by-push.contain.test.mjs
//   (LBP_SCRIPT=<path> runs it against another copy of the script)
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, mkdirSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const L = await import(process.env.LBP_SCRIPT ? pathToFileURL(resolve(process.env.LBP_SCRIPT)).href : './land-by-push.mjs');
process.env.LAND_TEST_FILE_TRANSPORT = '1';
const REPO = 'some-org/some-repo', R = `/repos/${REPO}/git/`;
const ENV = { PATH: '/usr/bin:/bin', GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: '/dev/null', LC_ALL: 'C' };
const ID = (name = 'Some One', email = 'someone@users.noreply.example') => ({ GIT_AUTHOR_NAME: name, GIT_AUTHOR_EMAIL: email, GIT_COMMITTER_NAME: name, GIT_COMMITTER_EMAIL: email, GIT_AUTHOR_DATE: '1700000000 +0000', GIT_COMMITTER_DATE: '1700000000 +0000' });
const g = (dir, args, env = {}, input) => execFileSync('git', ['-C', dir, ...args], { env: { ...ENV, ...ID(), ...env }, encoding: 'utf8', input }).replace(/\n$/, '');
const P = (n) => `lean/PEqualNP/Outside/L_meta_${n}.lean`;
const fileLine = (e) => `:000000 100644 ${'0'.repeat(40)} ${e.blob} A\t${e.path}`;

function world() {
  const root = mkdtempSync(join(tmpdir(), 'lbpc-')); const work = join(root, 'work'), remote = join(root, 'remote.git');
  mkdirSync(work); g(root, ['init', '-q', '--bare', '-b', 'main', remote]);
  for (const k of ['uploadpack.allowAnySHA1InWant', 'uploadpack.allowFilter']) g(root, ['--git-dir', remote, 'config', k, 'true']);
  g(work, ['init', '-q', '-b', 'main']); mkdirSync(join(work, 'lean/PEqualNP/Outside'), { recursive: true });
  writeFileSync(join(work, 'README'), 'base\n'); writeFileSync(join(work, P(1)), 'theorem a : True := trivial\n');
  g(work, ['add', '-A']); g(work, ['commit', '-q', '-m', 'base']); g(work, ['remote', 'add', 'origin', remote]); g(work, ['push', '-q', 'origin', 'main']);
  return { root, work, remote, n: 100, closed: new Set() };
}
const rg = (w, args, env, input) => g(w.root, ['--git-dir', w.remote, ...args], env, input);
// a fork-shaped pull request: ONE commit on `from` (main by default) adding `path`; refs/pull/<n>/head
function pr(w, { msg = 'Prove a step', from = 'main', path } = {}) {
  const n = String(++w.n); const p = path ?? P(n);
  g(w.work, ['checkout', '-q', '-B', `b${n}`, from]);
  writeFileSync(join(w.work, p), `theorem t${n} : True := trivial\n`); g(w.work, ['add', p]); g(w.work, ['commit', '-q', '-m', msg]);
  const head = g(w.work, ['rev-parse', 'HEAD']); g(w.work, ['push', '-q', 'origin', `HEAD:refs/pull/${n}/head`]); g(w.work, ['checkout', '-q', 'main']);
  return { pr: n, head, step: `L-meta-${n}`, path: p, blob: rg(w, ['rev-parse', `${head}:${p}`]), login: 'someone' };
}
function toMain(w, path, text = 'x\n') {
  g(w.work, ['checkout', '-q', 'main']); writeFileSync(join(w.work, path), text); g(w.work, ['add', path]); g(w.work, ['commit', '-q', '-m', 'lander']); g(w.work, ['push', '-q', 'origin', 'main']);
}

// THE FAKE HOST: GraphQL as the host answers it (the pull request's files are its change against the merge base with main), and
// the git data calls with real plumbing. `tamper` adds an entry to every written tree; `swapParents` reverses the commit's heads.
function fakeHost(w, { tamper, swapParents, refuseRef, ignoreIdent } = {}) {
  const calls = []; let k = 0;
  const ok = (args) => { try { rg(w, args); return true; } catch { return false; } };
  const pulls = (q) => {
    const data = {};
    for (const [, i, n, field] of q.matchAll(/p(\d+):pullRequest\(number:(\d+)\)\{(state|merged)/g)) {
      let head; try { head = rg(w, ['rev-parse', `refs/pull/${n}/head`]); } catch { data[`p${i}`] = null; continue; }
      if (field === 'merged') { data[`p${i}`] = { merged: !w.closed.has(n) && ok(['merge-base', '--is-ancestor', head, 'main']) }; continue; }
      const base = rg(w, ['merge-base', 'main', head]);
      const d = rg(w, ['diff-tree', '-r', '--no-renames', '--name-status', base, head]).split('\n').filter(Boolean).map((l) => l.split('\t'));
      data[`p${i}`] = { state: w.closed.has(n) ? 'CLOSED' : 'OPEN', headRefOid: head, files: { totalCount: d.length, nodes: d.slice(0, 2).map((x) => ({ path: x[1], changeType: x[0] === 'A' ? 'ADDED' : 'MODIFIED' })) } };
    }
    for (const [, i, spec] of q.matchAll(/b(\d+):object\(expression:"([^"]+)"\)/g)) {
      try { const oid = rg(w, ['rev-parse', spec]); data[`b${i}`] = { oid, byteSize: Number(rg(w, ['cat-file', '-s', oid])) }; } catch { data[`b${i}`] = null; }
    }
    for (const [, i, oid] of q.matchAll(/c(\d+):object\(oid:"([0-9a-f]{40})"\)/g)) {
      const ps = rg(w, ['rev-list', '--parents', '-n', '1', oid]).split(' ').slice(1);
      data[`c${i}`] = { parents: { totalCount: ps.length, nodes: ps.slice(0, 2).map((oid) => ({ oid })) } };
    }
    return data;
  };
  const host = (method, path, body) => {
    calls.push({ method, path, body });
    if (method === 'POST' && path === '/graphql') return { status: 200, json: { data: { repository: pulls(body.query) } } };
    if (method === 'GET' && path === `${R}ref/heads/main`) return { status: 200, json: { object: { sha: rg(w, ['rev-parse', 'refs/heads/main']) } } };
    if (method === 'POST' && path === `${R}trees`) {
      const env = { GIT_INDEX_FILE: join(w.root, `index-${++k}`) };
      const entries = [...body.tree, ...(tamper ? [{ path: 'EXTRA', mode: '100644', type: 'blob', sha: rg(w, ['hash-object', '-w', '--stdin'], {}, 'extra\n') }] : [])];
      try {
        rg(w, ['read-tree', body.base_tree], env);
        rg(w, ['update-index', '--add', '--index-info'], env, entries.map((t) => `${t.mode} ${t.sha}\t${t.path}\n`).join(''));
        return { status: 201, json: { sha: rg(w, ['write-tree'], env) } };
      } finally { rmSync(env.GIT_INDEX_FILE, { force: true }); }
    }
    if (method === 'POST' && path === `${R}commits`) {
      const ps = swapParents ? [body.parents[0], ...body.parents.slice(1).reverse()] : body.parents;
      // as the host does: author and committer from the body when given, else the App's own identity (ignoreIdent: a host that drops them)
      const au = !ignoreIdent && body.author ? body.author : { name: 'landing-app', email: 'app@example.invalid' }, co = !ignoreIdent && body.committer ? body.committer : au;
      return { status: 201, json: { sha: rg(w, ['commit-tree', body.tree, ...ps.flatMap((p) => ['-p', p]), '-m', body.message], { ...ID(au.name, au.email), GIT_COMMITTER_NAME: co.name, GIT_COMMITTER_EMAIL: co.email }) } };
    }
    if (method === 'PATCH' && path === `${R}refs/heads/main`) {
      const cur = rg(w, ['rev-parse', 'refs/heads/main']);
      if (refuseRef) return { status: 422, json: { message: 'Repository rule violations found' } };
      if (body.force !== false || !ok(['merge-base', '--is-ancestor', cur, body.sha])) return { status: 422, json: { message: 'Update is not a fast forward' } };
      rg(w, ['update-ref', 'refs/heads/main', body.sha, cur]);
      return { status: 200, json: { object: { sha: body.sha } } };
    }
    return { status: 404, json: { message: 'Not Found' } };
  };
  return { host, calls };
}
function land(w, list, { hostOpts, ...opts } = {}) {
  const lines = []; const dir = mkdtempSync(join(w.root, 'store-')); const h = fakeHost(w, hostOpts);
  const refs = () => rg(w, ['for-each-ref', '--format=%(refname) %(objectname)']).split('\n').filter((l) => !l.startsWith('refs/heads/main '));
  const before = refs();
  const res = L.run({ dir, remote: w.remote, listJson: JSON.stringify(list), shape: 'contain', repo: REPO, host: h.host, log: (s) => lines.push(...s.split('\n')), waitMs: () => 0, parentsOf: () => { throw new Error('no parents read in contain'); }, ...opts });
  assert.deepEqual(refs(), before, 'no ref but main is ever written');
  return { res, lines, calls: h.calls, dir: resolve(dir), main: rg(w, ['rev-parse', 'main']) };
}
const why = (res, n) => res.find((r) => r.pr === n)?.why ?? 'landed';
const writes = (calls) => calls.filter((c) => !(c.method === 'GET' || (c.method === 'POST' && c.path === '/graphql'))).map((c) => `${c.method} ${c.path}`);

test('contain a: three fork-shaped heads land by ONE commit [old tip, h1, h2, h3]; main fast-forwards; the tree diff is exactly the three files; the octopus grammar', () => {
  const w = world(); const old = rg(w, ['rev-parse', 'main']);
  const list = [pr(w), pr(w), pr(w)];
  const { res, lines, calls, main, dir } = land(w, list);
  assert.deepEqual(res, list.map((e) => ({ pr: e.pr, landed: true })));
  // the store holds each head COMMIT, but no head tree and no landed file: nothing of a head was fetched but its commit text
  const has = (o) => { try { g(w.root, ['--git-dir', dir, 'cat-file', '-e', o], { GIT_NO_LAZY_FETCH: '1' }); return true; } catch { return false; } };
  for (const e of list) assert.deepEqual([has(e.head), has(rg(w, ['rev-parse', `${e.head}^{tree}`])), has(e.blob)], [true, false, false], e.pr);
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', main]).split(' ').slice(1), [old, ...list.map((e) => e.head)]);
  assert.equal(rg(w, ['log', '-1', '--format=%s', main]), 'Land 3 proofs');
  assert.equal(rg(w, ['log', '-1', '--format=%an <%ae>|%cn <%ce>', main]), 'pequalnp <noreply@pequalnp.com>|pequalnp <noreply@pequalnp.com>', 'CONTAIN-IDENT: author and committer are ours (RED on 49ce160f: the App\'s own identity)');
  const cw = calls.find((c) => c.method === 'POST' && c.path === `${R}commits`);
  assert.deepEqual([cw.body.author, cw.body.committer], [{ name: 'pequalnp', email: 'noreply@pequalnp.com' }, { name: 'pequalnp', email: 'noreply@pequalnp.com' }]);
  for (const e of list) assert.equal(rg(w, ['merge-base', '--is-ancestor', e.head, main]), '');
  assert.deepEqual(rg(w, ['diff-tree', '-r', '--no-renames', '--raw', '--full-index', old, main]).split('\n').sort(), list.map(fileLine).sort());
  for (const e of list) { assert.ok(lines.includes(`in the chain #${e.pr}`)); assert.ok(lines.includes(`landed #${e.pr}`)); }
  assert.ok(!lines.some((l) => /by our commit|left out/.test(l)), lines.join('\n'));
  assert.ok(lines.includes('pushed: these heads are on main'));
  assert.match(lines.join('\n'), /^contain: 3 of 3 landed pull requests read merged after [0-9]+\.[0-9] s$/m);
  assert.deepEqual(writes(calls), [`POST ${R}trees`, `POST ${R}commits`, `PATCH ${R}refs/heads/main`], 'the only writes: the tree, the commit, the one ref update');
  assert.deepEqual(calls.find((c) => c.method === 'PATCH').body, { sha: main, force: false });
  assert.equal(calls.filter((c) => c.path === '/graphql' && c.body.query.includes('headRefOid')).length, 1, 'one pulls read');
});

test('contain b: each rehearsal refusal is left out with its fixed reason; the good ones still land', () => {
  const w = world();
  const good1 = pr(w), good2 = pr(w);
  // two parents: a merge of a side commit, its tree main plus the file (the pull request still adds one file)
  const two = (() => { const e = pr(w); g(w.work, ['checkout', '-q', '-B', 'side', 'main']); g(w.work, ['commit', '-q', '--allow-empty', '-m', 'side']);
    const m = g(w.work, ['commit-tree', `${e.head}^{tree}`, '-p', 'main', '-p', 'side', '-m', 'Prove a step']); g(w.work, ['push', '-q', '-f', 'origin', `${m}:refs/pull/${e.pr}/head`]); g(w.work, ['checkout', '-q', 'main']); return { ...e, head: m }; })();
  // parent not on main: one commit on an empty commit that never reached main
  g(w.work, ['checkout', '-q', '-B', 'away', 'main']); g(w.work, ['commit', '-q', '--allow-empty', '-m', 'away']); g(w.work, ['checkout', '-q', 'main']);
  const offMain = pr(w, { from: 'away' });
  const text = pr(w, { msg: 'Prove a step\n\nmore lines' });
  const onMain = pr(w);
  const same1 = pr(w), same2 = pr(w, { path: P('same') }); const same3 = pr(w, { path: P('same') });
  const dup = pr(w);
  const moved = pr(w); g(w.work, ['checkout', '-q', `b${moved.pr}`]); writeFileSync(join(w.work, 'README'), 'x\n'); g(w.work, ['commit', '-qam', 'more']); g(w.work, ['push', '-q', '-f', 'origin', `HEAD:refs/pull/${moved.pr}/head`]); g(w.work, ['checkout', '-q', 'main']);
  const other = { ...pr(w), blob: good1.blob };
  toMain(w, onMain.path);
  const old = rg(w, ['rev-parse', 'main']);
  const { res, main } = land(w, [good1, two, offMain, text, onMain, same1, same2, same3, dup, dup, moved, other, good2]);
  assert.equal(why(res, good1.pr), 'landed'); assert.equal(why(res, good2.pr), 'landed'); assert.equal(why(res, same1.pr), 'landed');
  assert.equal(why(res, two.pr), 'the head is not one commit with one parent');
  assert.equal(why(res, offMain.pr), "the head's parent is not on main");
  assert.equal(why(res, text.pr), 'the commit message is more than one line');
  assert.equal(why(res, onMain.pr), 'the path already exists on main');
  // (the octopus's collision rule, reused: EVERY entry of a path or pull request named twice is left out, not only the later one)
  assert.equal(why(res, same2.pr), 'the list names this path or pull request twice');
  assert.equal(why(res, same3.pr), 'the list names this path or pull request twice');
  assert.deepEqual(res.filter((r) => r.pr === dup.pr).map((r) => r.why), ['the list names this path or pull request twice', 'the list names this path or pull request twice']);
  assert.equal(why(res, moved.pr), 'the pull request head moved after the check');
  assert.equal(why(res, other.pr), 'the added file is not the listed content');
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', main]).split(' ').slice(1), [old, good1.head, same1.head, good2.head]);
  assert.deepEqual(rg(w, ['diff-tree', '-r', '--no-renames', '--raw', '--full-index', old, main]).split('\n').sort(), [good1, same1, good2].map(fileLine).sort());
});

test('contain c: main moves between build and ref update: not a fast-forward, rebuilt on the new tip, lands on attempt 2; a path main gained is left out', () => {
  const w = world(); const list = [pr(w), pr(w), pr(w)];
  let tipBefore;
  const beforePush = (attempt) => { if (attempt === 1) { toMain(w, list[1].path, 'squash landed\n'); tipBefore = rg(w, ['rev-parse', 'main']); } };
  const { res, lines, calls, main } = land(w, list, { beforePush });
  assert.deepEqual(res.map((r) => r.landed), [true, false, true]);
  assert.equal(why(res, list[1].pr), 'the path already exists on main');
  assert.deepEqual(rg(w, ['rev-list', '--parents', '-n', '1', main]).split(' ').slice(1), [tipBefore, list[0].head, list[2].head]);
  assert.deepEqual(rg(w, ['diff-tree', '-r', '--no-renames', '--raw', '--full-index', tipBefore, main]).split('\n').sort(), [list[0], list[2]].map(fileLine).sort());
  assert.match(lines.join('\n'), /^attempt 1: tip .*: refused, not a fast-forward$/m); assert.match(lines.join('\n'), /^attempt 2: tip .*: pushed$/m);
  assert.deepEqual(writes(calls), [`POST ${R}trees`, `POST ${R}commits`, `PATCH ${R}refs/heads/main`, `POST ${R}trees`, `POST ${R}commits`, `PATCH ${R}refs/heads/main`]);
  assert.equal(calls.filter((c) => c.path === '/graphql' && c.body.query.includes('headRefOid')).length, 1, 'the pulls are read once a run; only the tip is checked again');
  assert.ok(lines.includes(`landed #${list[0].pr}`) && !lines.includes(`landed #${list[1].pr}`));
});

test('contain d: the guard: a tree with one more entry, the heads in another order, or a commit not by our identity (CONTAIN-IDENT) is a FAULT and nothing is pushed', () => {
  for (const [hostOpts, re] of [[{ tamper: true }, /differs from the old by more than the landed files: nothing is pushed/], [{ swapParents: true }, /not our tree on our parents: nothing is pushed/], [{ ignoreIdent: true }, /not by our identity: nothing is pushed/]]) {
    const w = world(); const old = rg(w, ['rev-parse', 'main']); const list = [pr(w), pr(w)];
    let calls;
    assert.throws(() => { const h = fakeHost(w, hostOpts); calls = h.calls; L.run({ dir: mkdtempSync(join(w.root, 'store-')), remote: w.remote, listJson: JSON.stringify(list), shape: 'contain', repo: REPO, host: h.host, log: () => {}, waitMs: () => 0 }); },
      (err) => re.test(err.message) && err.results.every((r) => r.landed === false));
    assert.equal(rg(w, ['rev-parse', 'main']), old);
    assert.ok(!calls.some((c) => c.method === 'PATCH'), 'no ref update');
  }
});

test('contain d2: a ref update refused while main did NOT move is a FAULT at once: one try, main read back, nothing landed', () => {
  const w = world(); const old = rg(w, ['rev-parse', 'main']); const list = [pr(w)];
  const h = fakeHost(w, { refuseRef: true });
  assert.throws(() => L.run({ dir: mkdtempSync(join(w.root, 'store-')), remote: w.remote, listJson: JSON.stringify(list), shape: 'contain', repo: REPO, host: h.host, log: () => {}, waitMs: () => 0 }),
    (err) => /refused and main did not move: nothing landed, nothing forced/.test(err.message) && err.results.every((r) => r.landed === false));
  assert.equal(rg(w, ['rev-parse', 'main']), old);
  assert.deepEqual(h.calls.filter((c) => c.path.endsWith('heads/main')).map((c) => c.method), ['PATCH', 'GET']);
});

test('contain e: the allow-list refuses a ref, branch, pull request, comment or label call and a GraphQL mutation, before sending', () => {
  const sent = []; const call = L.containCall(REPO, (m, p, b) => { sent.push([m, p]); return { status: 200, json: {} }; });
  const sha = 'a'.repeat(40);
  for (const [m, p, b] of [['PATCH', `${R}refs/heads/other`, { sha, force: false }], ['POST', `${R}refs`, { ref: 'refs/heads/x', sha }], ['DELETE', `${R}refs/heads/main`],
    ['PATCH', `${R}refs/heads/main`, { sha, force: true }], ['PATCH', `${R}refs/heads/main`, { sha }], ['PUT', `/repos/${REPO}/pulls/1/merge`, {}], ['PATCH', `/repos/${REPO}/pulls/1`, { state: 'closed' }],
    ['POST', `/repos/${REPO}/issues/1/comments`, { body: 'x' }], ['POST', `/repos/${REPO}/issues/1/labels`, { labels: ['x'] }], ['POST', `/repos/${REPO}/git/tags`, {}],
    ['GET', `/repos/other/repo/git/ref/heads/main`], ['GET', `${R}commits/main`],
    ['POST', '/graphql', { query: 'mutation{addComment(input:{subjectId:"x",body:"y"}){clientMutationId}}' }], ['POST', '/graphql', { query: 'query{viewer{login}} mutation{x}' }], ['POST', '/graphql', { query: '  mutation{x}' }]]) {
    assert.throws(() => call(m, p, b), /the contain shape refuses the call/, `${m} ${p}`);
  }
  assert.deepEqual(sent, [], 'nothing refused ever reached the host');
  for (const [m, p, b] of [['POST', '/graphql', { query: 'query{repository(owner:"a",name:"b"){p0:pullRequest(number:1){merged}}}' }], ['GET', `${R}ref/heads/main`], ['GET', `${R}commits/${sha}`],
    ['POST', `${R}trees`, {}], ['POST', `${R}commits`, {}], ['PATCH', `${R}refs/heads/main`, { sha, force: false }]]) call(m, p, b);
  assert.equal(sent.length, 6, 'the six allowed calls pass');
  // a quoted path that merely contains the word is not a mutation
  call('POST', '/graphql', { query: 'query{repository(owner:"a",name:"b"){b0:object(expression:"x:lean/PEqualNP/Outside/L_mutation_1.lean"){...on Blob{oid}}}}' });
  assert.equal(sent.length, 7);
});

test('contain: the default shape and the shape list are unchanged; contain is independent of LAND_OUR_COMMIT', () => {
  assert.equal(L.SHAPE, 'octopus'); assert.deepEqual(L.SHAPES, ['octopus', 'chain', 'blobs']); assert.equal(L.CONTAIN, 'contain');
  const saved = process.env.LAND_OUR_COMMIT; process.env.LAND_OUR_COMMIT = '1';
  try {
    const w = world(); const good = pr(w), text = pr(w, { msg: 'a\nb' });
    const { res, lines } = land(w, [good, text]);
    assert.equal(why(res, good.pr), 'landed'); assert.equal(why(res, text.pr), 'the commit message is more than one line');
    assert.ok(!lines.some((l) => l.includes('by our commit')));
  } finally { if (saved === undefined) delete process.env.LAND_OUR_COMMIT; else process.env.LAND_OUR_COMMIT = saved; }
});
