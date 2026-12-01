// PULLS-REREAD (1 Dec): the blobs shape's pulls read when a call fails (run 46596817779: three of six calls answered HTTP 502 and
// their 150 entries were left out). No network: the host is a stub answering the job's own query text; a "failed call" is a null.
//   node --test .github/scripts/land-by-push.pulls.test.mjs        (LBP_SCRIPT=<path> to run it against another copy of the script)
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';
import { resolve } from 'node:path';

const L = await import(process.env.LBP_SCRIPT ? pathToFileURL(resolve(process.env.LBP_SCRIPT)).href : './land-by-push.mjs');
const hex = (n, c) => (c + String(n)).padStart(40, c);
const entry = (n) => ({ pr: String(n), head: hex(n, 'a'), step: `L-meta-${n}`, path: `lean/PEqualNP/Outside/V_meta_${n}__k1.lean`, blob: hex(n, 'b'), login: 'someone' });
const listOf = (n) => Array.from({ length: n }, (_, i) => entry(1000 + i));
// the host: for each pull request the query names, its answer from `table` (default: open, at the listed head, one added file, the listed blob)
function host(list, { table = {}, failsWhen = () => false } = {}) {
  const calls = [], by = Object.fromEntries(list.map((e) => [e.pr, e]));
  const post = (q) => {
    const asked = [...q.matchAll(/p(\d+):pullRequest\(number:(\d+)\)/g)].map((x) => [x[1], x[2]]);
    const call = { n: asked.length, prs: asked.map((a) => a[1]), ok: !failsWhen(asked.length, calls.length, asked.map((a) => a[1])) };
    calls.push(call);
    if (!call.ok) return null;
    const data = {};
    for (const [k, pr] of asked) {
      const e = by[pr], t = table[pr] ?? {};
      assert.ok(q.includes(`b${k}:object(expression:"${e.head}:${e.path}")`), 'the blob is asked at the LISTED head and path, beside its pull request');
      data[`p${k}`] = t.gone ? null : { state: t.state ?? 'OPEN', headRefOid: t.head ?? e.head, files: { totalCount: t.files ?? 1, nodes: [{ path: t.path ?? e.path, changeType: t.type ?? 'ADDED' }] } };
      data[`b${k}`] = t.blob === null ? null : { oid: t.blob ?? e.blob };
    }
    return data;
  };
  return { post, calls };
}
const gate = () => assert.equal(typeof L.PULLS_SPLITS, 'number', 'RED on the script without the change: a failed call is never read again (its entries are left out), and there is no seam to show it offline');
// readBlobs' verdicts with no git at all: only left-out entries are compared here (an entry that stands would fetch its file)
const noGit = Object.assign(() => { throw new Error('git must not be called'); }, { ok: () => { throw new Error('git must not be called'); } });

test('pulls: every call answers: the same calls as before (50 a call), every entry read once, the fields as before', () => {
  gate();
  const list = listOf(120), h = host(list), got = L.apiPullsMany('some-org/some-repo', 't', h.post)(list);
  assert.deepEqual(h.calls.map((c) => c.n), [50, 50, 20]);
  assert.equal(Object.keys(got).length, 120);
  assert.deepEqual(got['1000'], { state: 'OPEN', head: hex(1000, 'a'), files: 1, path: entry(1000).path, type: 'ADDED', blob: hex(1000, 'b') });
});

test('pulls: the query for one entry is the text the script sent before the change', () => {
  gate();
  let seen; const e = entry(7);
  L.apiPullsMany('some-org/some-repo', 't', (q) => { seen = q; return null; })([e]);
  assert.equal(seen, `query{repository(owner:"some-org",name:"some-repo"){p0:pullRequest(number:7){state headRefOid files(first:2){totalCount nodes{path changeType}}} b0:object(expression:"${e.head}:${e.path}"){...on Blob{oid}}}}`);
});

test('pulls: the measured fault (three of six calls fail, 264 listed): each failed call is read again in halves and no entry is left out', () => {
  gate();
  const list = listOf(264); let big = 0;
  const h = host(list, { failsWhen: (n) => n === 50 && [2, 3, 4].includes(++big) });   // the second, third and fourth 50-entry calls fail
  const got = L.apiPullsMany('some-org/some-repo', 't', h.post)(list);
  assert.equal(Object.keys(got).length, 264, 'before the change: 114 read, 150 left out');
  assert.deepEqual(h.calls.map((c) => `${c.n}${c.ok ? '' : 'x'}`), ['50', '50x', '25', '25', '50x', '25', '25', '50x', '25', '25', '50', '14']);
  const answered = h.calls.filter((c) => c.ok).flatMap((c) => c.prs);
  assert.equal(new Set(answered).size, answered.length, 'no entry is answered twice: an entry stands on ONE answer');
  assert.deepEqual([...answered].sort(), list.map((e) => e.pr).sort());
});

test('pulls: a half that fails is halved once more (25, then 13 and 12), and no further', () => {
  gate();
  const list = listOf(50), h = host(list, { failsWhen: (n) => n > 12 });
  const got = L.apiPullsMany('some-org/some-repo', 't', h.post)(list);
  assert.deepEqual(h.calls.map((c) => `${c.n}${c.ok ? '' : 'x'}`), ['50x', '25x', '13x', '12', '25x', '13x', '12']);
  assert.equal(Object.keys(got).length, 24, 'the two 12-entry calls answered; the 13-entry calls are not split again');
  const out = L.readBlobs(noGit, list.filter((e) => !got[e.pr]), got);
  assert.ok(Object.values(out).every((v) => v.why === 'the head could not be read'), 'an entry no call answered is left out, with the reason it had before');
});

test('pulls: an outage is bounded: after PULLS_FAILS_MAX failed calls nothing is read again, and every entry is left out as before', () => {
  gate();
  for (const n of [264, 300, 500]) {
    const list = listOf(n), h = host(list, { failsWhen: () => true });
    const got = L.apiPullsMany('some-org/some-repo', 't', h.post)(list);
    assert.deepEqual(got, {});
    const chunks = Math.ceil(n / L.PULLS_CHUNK);
    assert.equal(h.calls.length, chunks + 6, `${n} entries: ${chunks} calls before the change, six more now (three halvings), never more`);
    assert.ok(h.calls.slice(7).every((c) => c.n === 50 || c.n === n % 50), 'once the budget is spent every later call is a first read, as before the change');
    const out = L.readBlobs(noGit, list, got);
    assert.deepEqual([...new Set(Object.values(out).map((v) => v.why))], ['the head could not be read']);
  }
});

test('pulls: a read after a failed call is judged exactly as a first read: moved head, closed, two files, another path, modified, other content, no answer', () => {
  gate();
  const list = listOf(60);
  const table = { 1001: { head: hex(9, 'c') }, 1002: { state: 'CLOSED' }, 1003: { state: 'MERGED' }, 1004: { files: 2 }, 1005: { path: 'lean/PEqualNP/Outside/V_meta_1__k1.lean' }, 1006: { type: 'MODIFIED' }, 1007: { blob: hex(9, 'd') }, 1008: { blob: null }, 1009: { gone: true }, 1055: { head: hex(8, 'c') } };
  const first = L.apiPullsMany('some-org/some-repo', 't', host(list, { table }).post)(list);
  const h = host(list, { table, failsWhen: (n) => n > 13 });
  const again = L.apiPullsMany('some-org/some-repo', 't', h.post)(list);
  assert.ok(h.calls.some((c) => !c.ok) && h.calls.length > 2);
  assert.deepEqual(again, first, 'what a later read returns is what the first read would have returned, field for field');
  const bad = list.filter((e) => table[e.pr]);
  const why = Object.fromEntries(Object.entries(L.readBlobs(noGit, bad, again)).map(([k, v]) => [k, v.why]));
  assert.deepEqual(why, { 1001: 'the pull request head moved after the check', 1002: 'the pull request is not open', 1003: 'the pull request is not open', 1004: 'the pull request does not add exactly the listed file', 1005: 'the pull request does not add exactly the listed file', 1006: 'the pull request does not add exactly the listed file', 1007: 'the added file is not the listed content', 1008: 'the added file is not the listed content', 1009: 'the head could not be read', 1055: 'the pull request head moved after the check' });
});

test('pulls: an entry that is not plain still stops the read before any call, in a later read too', () => {
  gate();
  const list = listOf(3); list[2] = { ...list[2], path: 'lean/PEqualNP/Outside/V_meta_1__k1.lean"){oid}' };
  const h = host(list);
  assert.throws(() => L.apiPullsMany('some-org/some-repo', 't', h.post)(list), /no plain entry/);
  assert.equal(h.calls.length, 0);
  assert.throws(() => L.apiPullsMany('not a repository', 't', h.post), /no plain repository name/);
});
