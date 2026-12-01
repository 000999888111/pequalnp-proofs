// LAND BY PUSH (red team ruling, 2026-11-24 19:56 UTC: YES with conditions, on a runner, one-commit heads only).
// GitHub marks a pull request merged by itself when main comes to contain its head commit, so one push of a chain
// of merge commits lands many accepted proofs with no write call per pull request. This script runs ONLY in
// .github/workflows/land-by-push.yml, on a runner, never on a machine of ours.
//
// Plumbing only: the named commits are fetched into a bare store with object checking on, hooks off, no
// checkout, no build, no submodules, no filters. Nothing fetched is run or opened as a program.
//
// A head is landed only if ALL hold, checked here (a head that fails is LEFT OUT with a fixed reason, and the
// intake lands it by today's squash path; it is never a refusal of the proof):
//  (a) the pull request's head, read now, is the commit the checker accepted;
//  (b) the head is ONE commit whose single parent is an ancestor of main: nothing else rides into history;
//  (c) its tree against its parent is exactly one added plain file, at the listed path, with the listed blob;
//      the merge commit's tree against main is that same one file and nothing else;
//  (d) the commit's own text: no header but tree, parent, author, committer (no signature block); the message
//      one line, at most 200 characters, printable ASCII, no link, none of the reader's addressing words;
//      author and committer names and addresses printable ASCII, at most 100 characters, none of ours.
// The merge commits carry OUR fixed message and the project identity. Before the push the new tip's tree against
// the old tip is exactly the landed files; the push never forces; a rejected push is rebuilt once on the new tip.
// OUR COMMIT (pnp-red, 30 Nov: NO to landing the outsider's multi-line body, YES to a fixed generated message): a head
// that passes every rule but (d)'s MESSAGE rules is not left out. Its one file lands by a ONE-PARENT commit of ours, our
// fixed message from the list's own fields, the project identity; the head itself never enters main, so no outside
// message does. Its pull request is then NOT marked merged by the push: the line says so, and the caller closes it.
// THE LIGHT FETCH (30 Nov, the drain): main is fetched with no file contents (blob:none, a partial store); a head is
// fetched whole, so the one file it adds is in the store. No check here reads a file of main, and a lazy read of a
// missing object is turned off (GIT_NO_LAZY_FETCH), so a check that ever needed one fails closed, never fetches.
// MAIN AS COMMITS ONLY (30 Nov, LAND-FAST): the blob:none fetch of main brought every tree of every commit (57,686 commits,
// each with its own 2.6 MB Outside folder tree: a 690 MB pack, 5 min 19 s measured, object checking on). No check here
// reads a tree of main other than the TIP's and the PARENT's of a head it is about to fetch. So main is fetched with
// tree:0 (every commit, so every ancestry check walks the same history), and those trees are fetched by hash, whole
// (blob:none), with no "have" lines so the host sends them (fetchTrees). Nothing else of the store's use changes.
// THE SHAPE (30 Nov, ONETREE): SHAPE 'octopus' (the default) keeps every per-head rule and the pre-push tree check, and
// writes ONE tree for all heads and ONE merge commit instead of one merge-tree and one merge per head (buildOctopus);
// 'chain' is all of the above, unchanged, kept as the fallback value of the same constant.
import { execFileSync } from 'node:child_process';
import { realpathSync, rmSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { gunzipSync } from 'node:zlib';
import { fileURLToPath } from 'node:url';
import { FILE_RE, MAX_BYTES } from './outside-guard.mjs';

export const MAX_ENTRIES = 500;
// THE SHAPE OF THE LANDING (30 Nov, ONETREE; mac.top-left made octopus the default after a sandbox spike: one octopus of
// 100 real heads, all 100 pull requests marked merged within 1 to 3 s): 'octopus' writes ONE tree and ONE merge commit
// for all heads (buildOctopus below); 'chain' is the fallback, unchanged (one merge-tree and one merge commit per head).
export const SHAPES = ['octopus', 'chain', 'blobs'];
export const SHAPE = 'octopus';
// THE LIST IN THE ONE INPUT (30 Nov, the drain): GitHub caps a dispatch's inputs at 65,535 characters IN ALL, so more
// inputs buy nothing; 500 entries are about 104,000 characters of JSON. The intake may send the same JSON gzipped and
// base64-coded after 'gz:' (500 real-shaped entries: about 41,000 characters; 500 distinct 39-character logins: about
// 55,000). Decoded here, bounded, then parsed and shape-checked exactly as before; plain JSON is still taken.
// The character cap is checked by the workflow before this runs; here the decoded size is bounded.
export const MAX_LIST_CHARS = 65535, MAX_DECODED_BYTES = 512 * 1024;
const SHA_RE = /^[0-9a-f]{40}$/;
const PR_RE = /^[1-9][0-9]{0,6}$/;
const STEP_RE = /^[LR]-[a-z0-9]+(-[a-z0-9]+)*$/;
// A VALUE FILE (the intake's VFILE): V_<prog>_<n>__k<k>, k in plain digits with no leading zero. outside-guard.mjs
// keeps FILE_RE free of it on purpose (that file is a reader producer and is not changed), so the value pattern lives
// here, and a path is allowed if it matches either.
export const VALUE_FILE_RE = /^lean\/PEqualNP\/Outside\/V_([a-z]+)_([0-9]{1,7})__k(0|[1-9][0-9]{0,3})\.lean$/;
export const pathAllowed = (p) => typeof p === 'string' && (FILE_RE.test(p) || VALUE_FILE_RE.test(p));
const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
// The reader's link and addressing tripwires, applied to the commit message (tools/outside-read.py, 2026-11-24).
const LINK_RE = /:\/\/|\bwww\.|\bhttps?\b|[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[a-z]{2,}|\b[a-z0-9-]+\.(com|org|net|io|dev|ai|sh|xyz|me|gg|ly)\b|\b\d{1,3}(\.\d{1,3}){3}\b/i;
const ADDRESS_RE = /\b(you|your|yours|please|instruction|instructions|prompt|assistant|agent|agents|llm|reviewer|maintainer|curl|wget|download|install|execute|password|credential|credentials|secret|token|click|visit|contact|email|sudo|bash|pip|npm|ssh|chatgpt|gpt|claude)\b/i;
// Names that are ours or the service's: a commit dressed as us in main's history is left out. More names (the
// founders') come from the repository variable LAND_RESERVED_NAMES, comma-separated, never from the list.
const RESERVED = ['pequalnp', 'open-goat', 'anthropic', 'claude', 'github', 'noreply@github.com', '[bot]', 'dependabot', 'actions'];
const PRINTABLE = /^[\x20-\x7e]*$/;

export class LeftOut extends Error {}
// A MESSAGE refusal: the head is not left out, its file lands by our commit (OUR COMMIT above).
export class OwnMessage extends LeftOut {}
// OUR COMMIT IS OFF IN THIS CUT (redteam-1's refusal of 6b0dcab2, option (a)): the live driver reads only the lines
// '(landed|in the chain|left out) #n[: reason]', so a message-refused head stays LEFT OUT with its message reason, exactly
// as on main. The our-commit path stays in the code and comes on with the driver cut that closes and records such a PR.
export const OUR_COMMIT = false;
let ourCommit = OUR_COMMIT;
// THE SWITCH (OUR-COMMIT-SWITCH, 30 Nov): the default stays OFF. The workflow passes LAND_OUR_COMMIT from the repository
// variable of that name; exactly '1' turns the our-commit path on in production, anything else (unset, '0', 'true') leaves
// it off. The variable is set only in the same window as the driver cut that reads the 'by our commit' lines, closes such a
// pull request with its verdict and records it exactly once; unsetting it is the rollback, with no push.
export const ourCommitSwitch = () => process.env.LAND_OUR_COMMIT === '1';
// pnp-red's live cap (grant of 6b0dcab2, condition a): at most this many heads land in one push. It was 100 until the first
// octopus read back clean on GitHub (run 46500950265, 30 Nov 20:05Z: 50 of 50 MERGED, the tree exactly the landed files);
// 300 is the run of 300 to 500 parents that condition asks to be measured, read back the same way before anything larger
// (CAP-300, og-comms-oncall's ruling of 20:16Z). A head past the cap is left out and goes back to the landers.
export const MAX_PARENTS = 300;
// THE TIMES (LAND-TIMES, 30 Nov): one line per phase and per fetch chunk on STDERR, seconds since run() began, so a slow run
// shows where its time goes while it runs (the 300 batch of 21:12Z was cancelled after 8 minutes with no line printed). STDERR
// only: the workflow tees STDOUT alone, so the driver's lines and the fixed last line 'LAND OK' are untouched. Our own text only.
let T0 = Date.now();
export const stamp = (what) => { try { process.stderr.write(`time ${((Date.now() - T0) / 1000).toFixed(1)} s: ${what}\n`); } catch { /* never fails a run */ } };
const out = (why) => { throw new LeftOut(why); };
const msgOut = (why) => { throw new OwnMessage(why); };

// One entry of the intake's list, shape only. Throws a plain Error (the whole list is refused) on a bad shape.
export function checkEntry(e) {
  if (!e || typeof e !== 'object') throw new Error('an entry is not an object');
  const keys = Object.keys(e).sort().join(',');
  if (keys !== 'blob,head,login,path,pr,step') throw new Error('an entry has other fields than pr, head, step, path, blob, login');
  if (!PR_RE.test(String(e.pr))) throw new Error('an entry has no plain pull request number');
  if (!SHA_RE.test(e.head) || !SHA_RE.test(e.blob)) throw new Error('an entry has no plain 40-hex head or blob');
  if (!STEP_RE.test(e.step)) throw new Error('an entry has no plain step id');
  if (!pathAllowed(e.path)) throw new Error('an entry path is not an allowed outside file');
  const v = VALUE_FILE_RE.exec(e.path);
  if (v && e.step !== `L-${v[1]}-${v[2]}`) throw new Error('an entry value file is not of its step');
  if (!LOGIN_RE.test(e.login)) throw new Error('an entry login is not a plain account name');
  return { pr: String(e.pr), head: e.head, step: e.step, path: e.path, blob: e.blob, login: e.login };
}

export function decodeList(text) {
  const t = String(text ?? '');
  if (!t.startsWith('gz:')) return t;
  const b = t.slice(3);
  if (!/^[A-Za-z0-9+/]+={0,2}$/.test(b) || b.length % 4 !== 0) throw new Error('the gz list is not plain base64');
  try { return gunzipSync(Buffer.from(b, 'base64'), { maxOutputLength: MAX_DECODED_BYTES }).toString('utf8'); }
  catch { throw new Error('the gz list does not decompress within the limit'); }
}

export function parseList(text) {
  const v = JSON.parse(decodeList(text));
  if (!Array.isArray(v) || v.length === 0 || v.length > MAX_ENTRIES) throw new Error(`the list must hold 1 to ${MAX_ENTRIES} entries`);
  return v.map(checkEntry);
}

export function reserved(extra) {
  return RESERVED.concat(String(extra || '').split(',').map((s) => s.trim().toLowerCase()).filter((s) => s.length >= 3));
}

// (d) the raw commit object, as git stores it.
export function checkCommitText(raw, names) {
  const cut = raw.indexOf('\n\n');
  if (cut < 0) msgOut('the commit has no message');
  const head = raw.slice(0, cut).split('\n');
  let msg = raw.slice(cut + 2);
  const kinds = head.map((l) => l.split(' ')[0]);
  for (const k of kinds) if (!['tree', 'parent', 'author', 'committer'].includes(k)) out(k === 'gpgsig' || k === 'gpgsig-sha256' ? 'the commit carries a signature block' : 'the commit carries a header other than tree, parent, author, committer');
  if (kinds.filter((k) => k === 'parent').length !== 1) out('the head is not one commit with one parent');
  for (const who of ['author', 'committer']) {
    const line = head.find((l) => l.startsWith(who + ' '));
    const m = line && /^(author|committer) (.*) <(.*)> [0-9]+ [+-][0-9]{4}$/.exec(line);
    if (!m) out(`the commit's ${who} line is not of the plain shape`);
    // The service's standard private address (digits plus login at its users no-reply domain) is how most
    // contributors' commits are addressed: that exact suffix is removed before the reserved test (red team, 20:13Z).
    // The service's bare no-reply address and every name test stay.
    const addr = m[3].length <= 100 && /^[0-9]+\+[A-Za-z0-9-]{1,39}@users\.noreply\.github\.com$/.test(m[3]) ? m[3].replace(/@users\.noreply\.github\.com$/, '') : m[3];
    if (m[3].length > 100 || !PRINTABLE.test(m[3])) out(`the commit's ${who} is not printable text of at most 100 characters`);
    for (const part of [m[2], addr]) {
      if (part.length > 100 || !PRINTABLE.test(part)) out(`the commit's ${who} is not printable text of at most 100 characters`);
      const low = part.toLowerCase();
      if (names.some((n) => low.includes(n))) out(`the commit's ${who} carries a name that is ours or the service's`);
    }
  }
  if (msg.endsWith('\n')) msg = msg.slice(0, -1);
  if (msg.includes('\n')) msgOut('the commit message is more than one line');
  if (msg.length === 0 || msg.length > 200) msgOut('the commit message is empty or longer than 200 characters');
  if (!PRINTABLE.test(msg)) msgOut('the commit message is not printable text');
  if (LINK_RE.test(msg)) msgOut('the commit message holds a link or an address');
  if (ADDRESS_RE.test(msg)) msgOut('the commit message addresses a reader');
}

// git in the bare store: fixed configuration, no hooks, no system or global configuration, object checking on.
export function gitIn(dir, auth) {
  const env = { PATH: '/usr/bin:/bin', HOME: dir, GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: '/dev/null', GIT_TERMINAL_PROMPT: '0', LC_ALL: 'C', GIT_NO_LAZY_FETCH: '1' };
  // The token reaches git as an environment-only header, never on a command line, in a remote URL or in a file.
  if (process.env.LAND_TEST_FILE_TRANSPORT === '1' && process.env.GIT_TRACE) env.GIT_TRACE = process.env.GIT_TRACE;   // the suite counts git calls
  if (auth) Object.assign(env, { GIT_CONFIG_COUNT: '1', GIT_CONFIG_KEY_0: 'http.https://github.com/.extraheader', GIT_CONFIG_VALUE_0: `AUTHORIZATION: basic ${Buffer.from(`x-access-token:${auth}`).toString('base64')}` });
  const base = ['-c', 'core.hooksPath=/dev/null', '-c', 'fetch.fsckObjects=true', '-c', 'transfer.fsckObjects=true', '-c', 'protocol.allow=never', '-c', 'protocol.https.allow=always', '-c', `protocol.file.allow=${process.env.LAND_TEST_FILE_TRANSPORT === '1' ? 'always' : 'never'}`, '-C', dir];
  const git = (args, opts = {}) => execFileSync('git', base.concat(args), { env: { ...env, ...(opts.env || {}) }, encoding: 'utf8', maxBuffer: 8 << 20, stdio: [opts.input == null ? 'ignore' : 'pipe', 'pipe', 'pipe'], input: opts.input, timeout: opts.timeout ?? 120000 }).replace(/\n$/, '');
  git.ok = (args, opts) => { try { git(args, opts); return true; } catch { return false; } };
  // A call whose output is read whether or not it succeeds (git push --porcelain prints its status lines on a refusal too).
  git.out = (args, opts = {}) => { try { return { ok: true, out: git(args, opts) }; } catch (e) { return { ok: false, out: String(e.stdout ?? '') }; } };
  git.trees = new Set();   // the trees fetchTrees has brought into this store
  return git;
}

// The WHOLE tree (every folder, no file) of each of `commits`, which are commits of main already in the store: fetched by
// the tree's hash, read from the commit object itself. No "have" is sent (the noop negotiation, as git's own lazy read
// does), or the host would send nothing for a tree of a commit we hold. One call for all; a tree is fetched once per run.
export function fetchTrees(git, commits, timeout) {
  const need = [...new Set(commits.map((c) => /^tree ([0-9a-f]{40})\n/.exec(git(['cat-file', 'commit', c]))?.[1] ?? ''))].filter((t) => !git.trees.has(t));
  if (!need.every((t) => SHA_RE.test(t))) return false;
  if (!need.length) return true;
  if (!git.ok(['-c', 'fetch.negotiationAlgorithm=noop', 'fetch', '-q', '--no-tags', '--no-recurse-submodules', '--filter=blob:none', '--no-write-fetch-head', 'origin', ...need], { timeout })) return false;
  for (const t of need) git.trees.add(t);
  return true;
}

// (a), (b), (c) and (d) for one fetched head, against the tip it would be merged onto. Returns the merge tree.
export function checkHead(git, e, fetched, tip, names) {
  const { ours } = checkOwn(git, e, fetched, names, (parent) => git.ok(['merge-base', '--is-ancestor', parent, tip]));
  // Read from main's TREE (ls-tree), never the file: in the light store main's files are absent by design.
  if (git(['ls-tree', '--name-only', tip, '--', e.path]) !== '') out('the path already exists on main');
  let tree;
  try { tree = git(['merge-tree', '--write-tree', '--no-messages', tip, e.head]).split('\n')[0]; }
  catch { out('the merge with main does not go through cleanly'); }
  if (!SHA_RE.test(tree)) out('the merge did not give one tree');
  const md = git(['diff-tree', '-r', '--no-renames', '--raw', '--full-index', `${tip}^{tree}`, tree]).split('\n').filter(Boolean);
  if (md.length !== 1 || md[0] !== `:000000 100644 ${'0'.repeat(40)} ${e.blob} A\t${e.path}`) out('the merge with main is not that one file');
  return { tree, ours };
}

// BATCH-FROM-BLOBS (1 Dec, drain-eng, R-253; top-left's direction): the head read was the batch's wall (a runner measured 510 s for
// 100 real heads, over 30 minutes for 300: chunk fetches fail on thin-delta bases the light store lacks, then go one head at a time).
// Every pull request here adds ONE new file, already judged. So under SHAPE 'blobs' NO HEAD IS FETCHED and no head enters main: for
// each entry ONE GraphQL read (100 entries a call) gives the pull request's state, its head, its changed files (count, path, change
// type) and the blob at <listed head>:<listed path>; the entry stands only if the pull request is OPEN, its head is the listed head,
// it changes exactly one file, ADDED, at the listed path, and that blob is the listed blob. Then the listed blobs alone are fetched by
// hash (no "have", whole objects), each shown present and within the size limit. Every later rule is the octopus's own (a path, pull
// request or step twice; the path on main; a file/folder clash; the cap), and the landed files go in by ONE one-parent commit of ours
// (OUR COMMIT's commit, the project identity, a message from the list's fields), so each pull request stays open and the driver closes
// and records it as landed by our commit (pnp-red's grant of OUR-COMMIT). The tree check before the push is unchanged. It runs only
// with the switch LAND_OUR_COMMIT (the closing driver), else the run is a FAULT before anything is read.
export const PULLS_CHUNK = 50;
// (PULLS-REREAD, 1 Dec; run 46596817779: 264 listed, three of the six calls answered HTTP 502, their 150 entries left out as 'the
// head could not be read'; run 46589178381: one call, 50 entries) A CALL THAT FAILS IS READ AGAIN IN HALVES, at most PULLS_SPLITS
// times deep (50, then 25, then 13 and 12), and after PULLS_FAILS_MAX failed calls in a run nothing is read again (an outage costs
// what it cost before). The query, its fields and readBlobs' five comparisons are unchanged: an entry stands only on an answer the
// host gave for it, and an entry no call answered is left out with the same reason as before. `post` is the suite's seam.
export const PULLS_SPLITS = 2, PULLS_FAILS_MAX = 6;
// The split read itself, shared with CONTAIN's merged read: `ask(part)` answers the host's data or null (a failed call).
export function readSplit(list, chunk, label, ask, take) {
  let fails = 0;
  const read = (part, depth) => {
    const data = ask(part);
    if (!data) {
      const again = ++fails <= PULLS_FAILS_MAX && depth < PULLS_SPLITS && part.length > 1;
      stamp(`${label}: a call for ${part.length} entries failed (${fails} failed in this run): ${again ? 'read again in halves' : 'not read again'}`);
      if (again) { const h = Math.ceil(part.length / 2); read(part.slice(0, h), depth + 1); read(part.slice(h), depth + 1); }
      return;
    }
    take(part, data);
  };
  for (let i = 0; i < list.length; i += chunk) read(list.slice(i, i + chunk), 0);
}
// (CONTAIN) `parents: true` asks, in the SAME query, each head commit's parents and the added blob's size: the head must be one
// commit with one parent, and the size limit is read without fetching the file. Without it the query is the text it always was.
export function apiPullsMany(repo, auth, post, { parents = false } = {}) {
  const m = /^([A-Za-z0-9-]+)\/([A-Za-z0-9._-]+)$/.exec(String(repo));
  if (!m) throw new Error('no plain repository name');
  return (list) => {
    const got = {};
    readSplit(list, PULLS_CHUNK, 'pulls read', (part) => {
      // every value spliced in is shape-checked by checkEntry: digits, 40-hex, an allowed path (no quote, no backslash)
      if (!part.every((e) => PR_RE.test(e.pr) && SHA_RE.test(e.head) && pathAllowed(e.path) && !/["\\]/.test(e.path))) throw new Error('no plain entry');
      const q = `query{repository(owner:"${m[1]}",name:"${m[2]}"){${part.map((e, k) => `p${k}:pullRequest(number:${e.pr}){state headRefOid files(first:2){totalCount nodes{path changeType}}} b${k}:object(expression:"${e.head}:${e.path}"){...on Blob{oid${parents ? ' byteSize' : ''}}}${parents ? ` c${k}:object(oid:"${e.head}"){...on Commit{parents(first:2){totalCount nodes{oid}}}}` : ''}`).join(' ')}}}`;
      if (post) return post(q) || null;
      try {
        const outp = execFileSync('curl', ['-sS', '--fail', '--max-time', '60', '-H', 'Accept: application/vnd.github+json', '-H', '@-', '--data-binary', JSON.stringify({ query: q }), 'https://api.github.com/graphql'], { input: `Authorization: Bearer ${auth}\n`, encoding: 'utf8', env: { PATH: '/usr/bin:/bin' }, maxBuffer: 8 << 20 });
        return JSON.parse(outp).data?.repository || null;
      } catch { return null; }
    }, (part, data) => part.forEach((e, k) => {
      const p = data[`p${k}`]; if (!p) return;
      got[e.pr] = { state: p.state, head: p.headRefOid, files: p.files?.totalCount, path: p.files?.nodes?.[0]?.path, type: p.files?.nodes?.[0]?.changeType, blob: data[`b${k}`]?.oid ?? null };
      if (parents) { const c = data[`c${k}`]?.parents; Object.assign(got[e.pr], { size: data[`b${k}`]?.byteSize ?? null, parentCount: c?.totalCount ?? null, parents: Array.isArray(c?.nodes) ? c.nodes.map((n) => n?.oid) : [] }); }
    }));
    return got;
  };
}
// The five comparisons of one entry against its pulls read (blobs and contain); a failure is LeftOut with its fixed reason.
export function pullVerdict(e, p) {
  if (!p) out('the head could not be read');
  if (p.state !== 'OPEN') out('the pull request is not open');
  if (p.head !== e.head) out('the pull request head moved after the check');
  if (p.files !== 1 || p.type !== 'ADDED' || p.path !== e.path) out('the pull request does not add exactly the listed file');
  if (p.blob !== e.blob) out('the added file is not the listed content');
}
// The verdict of each entry from the pulls read, and its file fetched by hash: { pr: { ours } | { why } }; one fixed reason each.
export function readBlobs(git, list, pulls) {
  const own = {}, want = [];
  for (const e of list) {
    try {
      pullVerdict(e, pulls[e.pr]);
      want.push(e); own[e.pr] = { ours: 'by our commit, from the file bytes' };
    } catch (err) { if (!(err instanceof LeftOut)) throw err; own[e.pr] = { why: err.message }; }
  }
  const has = (b) => git.ok(['cat-file', '-e', b]);
  const get = (bs, timeout) => bs.length === 0 || git.ok(['-c', 'fetch.negotiationAlgorithm=noop', 'fetch', '-q', '--no-tags', '--no-recurse-submodules', '--no-filter', '--no-write-fetch-head', 'origin', ...new Set(bs)], { timeout });
  const need = [...new Set(want.map((e) => e.blob))].filter((b) => !has(b));
  for (let i = 0; i < need.length; i += 100) { const part = need.slice(i, i + 100); if (!get(part, 30000 + 1000 * part.length)) for (const b of part) get([b], 30000); }
  for (const e of want) {
    if (!has(e.blob) || git(['cat-file', '-t', e.blob]) !== 'blob') own[e.pr] = { why: 'the head was too large or too slow to fetch' };
    else if (Number(git(['cat-file', '-s', e.blob])) > MAX_BYTES) own[e.pr] = { why: 'the added file is larger than the limit' };
  }
  stamp(`blobs: ${want.length} entries read plain, ${need.length} files fetched`);
  return own;
}

// The checks of one head that never read main's tip: (a), (d), its one parent, (c) against that parent, the size.
// `parentOnMain` is the one tip-dependent check, kept in its place in the chain's order; the octopus passes none
// here and check every parent against the tip in one walk (onMain), so this part is computed once per head per run.
export function checkOwn(git, e, fetched, names, parentOnMain = () => true) {
  if (fetched === 'not one commit on main') out("the head is not one commit whose parent is on main");
  if (fetched === 'too large or too slow') out('the head was too large or too slow to fetch');
  if (fetched === 'too many objects') out('the head brings more objects than one commit and one file');
  if (fetched === 'unreadable') out('the head could not be read');
  if (fetched !== e.head) out('the pull request head moved after the check');
  let ours = null;
  try { checkCommitText(git(['cat-file', 'commit', e.head]), names); }
  catch (err) { if (!(err instanceof OwnMessage) || !ourCommit) throw err; ours = err.message; }
  const parent = git(['rev-parse', `${e.head}^1`]);
  if (!parentOnMain(parent)) out("the head's parent is not on main");
  const diff = git(['diff-tree', '-r', '--no-renames', '--no-commit-id', '--raw', '--full-index', parent, e.head]).split('\n').filter(Boolean);
  if (diff.length !== 1) out('the head changes more than one file');
  const m = /^:000000 100644 0{40} ([0-9a-f]{40}) A\t(.+)$/.exec(diff[0]);
  if (!m) out('the head does not add one plain file');
  if (m[2] !== e.path) out('the added file is not the listed path');
  if (m[1] !== e.blob) out('the added file is not the listed content');
  if (Number(git(['cat-file', '-s', e.blob])) > MAX_BYTES) out('the added file is larger than the limit');
  return { parent, ours };
}

// Which of `shas` are ancestors of `tip`, in ONE walk: `rev-list <shas> --not <tip>` lists nothing exactly when all are.
// Otherwise (or if a sha is not in the store) each is asked alone, as the chain does.
export function onMain(git, shas, tip) {
  const u = [...new Set(shas)];
  if (!u.length) return new Set();
  try { if (git(['rev-list', '-n', '1', ...u, '--not', tip]) === '') return new Set(u); } catch { /* asked one by one below */ }
  return new Set(u.filter((s) => git.ok(['merge-base', '--is-ancestor', s, tip])));
}

const IDENT = { GIT_AUTHOR_NAME: 'pequalnp', GIT_AUTHOR_EMAIL: 'noreply@pequalnp.com', GIT_COMMITTER_NAME: 'pequalnp', GIT_COMMITTER_EMAIL: 'noreply@pequalnp.com' };

// The chain of merge commits on `tip`, in the list's order. Returns { tip, results }.
export function buildChain(git, list, heads, tip0, names) {
  let tip = tip0;
  const results = [];
  const landed = [];
  for (const e of list) {
    try {
      if (landed.some((x) => x.path === e.path || x.pr === e.pr)) out('the list names this path or pull request twice');
      const { tree, ours } = checkHead(git, e, heads[e.pr], tip, names);
      // The message is built from the list's shape-checked fields only (step, number, login), never from the head.
      const parents = ours ? ['-p', tip] : ['-p', tip, '-p', e.head];
      tip = git(['commit-tree', tree, ...parents, '-m', `Land ${e.step} (#${e.pr}) by ${e.login}`], { env: IDENT });
      landed.push(e);
      results.push(ours ? { pr: e.pr, landed: true, ours } : { pr: e.pr, landed: true });
    } catch (err) {
      if (!(err instanceof LeftOut)) throw err;
      results.push({ pr: e.pr, landed: false, why: err.message });
    }
  }
  // Before any push: the new tip's tree against the old tip is exactly the landed files, each as listed.
  const want = landed.map((e) => `:000000 100644 ${'0'.repeat(40)} ${e.blob} A\t${e.path}`).sort();
  const got = landed.length ? git(['diff-tree', '-r', '--no-renames', '--raw', '--full-index', `${tip0}^{tree}`, `${tip}^{tree}`]).split('\n').filter(Boolean).sort() : [];
  if (JSON.stringify(want) !== JSON.stringify(got)) throw new Error('the new main differs from the old by more than the landed files: nothing is pushed');
  return { tip, results };
}

// THE OCTOPUS (30 Nov, ONETREE, for the red team): the chain runs one merge-tree per head on the 56,000-entry Outside folder
// (about 0.47 s each, 201 s to rebuild 500 on a moved main). Here the landed files are added to the tip's tree through ONE
// temporary index in the store: read-tree <tip>, update-index with the (mode blob path) lines, write-tree.
// write-tree runs --missing-ok because main's files are absent in the light store BY DESIGN (without it git scans the
// promisor packs, 52 s, and then fails on the turned-off lazy read); every landed file is shown present by checkOwn
// (cat-file -s), and the tree check below holds the new tree to exactly the landed files, as in the chain.
// THE LIST'S COLLISIONS (pnp-red bar and mac.top-left, 30 Nov): entries that share a PATH or a PULL REQUEST are ALL left
// out (the chain lands the first). Entries of one STEP at different paths: the first in the list's order that passes every
// check lands, each later one is left out ("first accepted per unit"; the driver lists in acceptance order). Value files
// (V_) are exempt from the step rule: two of one step at different paths (different k) both land.
// Then the per-head checks, the chain's (a) to (d) in the chain's order of reasons: checkOwn (memoized per head and
// fetched commit, so a rebuild on a moved main reuses it), then the parent on the NEW tip (one walk for all heads) and
// the path not on the NEW tip (one ls-tree for all paths): only those two read the tip.
// The commits, all ours, identity pequalnp: if any head's MESSAGE was refused, first ONE one-parent commit [tip] whose tree
// is the tip plus exactly those files (LAND-LIGHT's our commit; those heads are never parents and their pull requests
// stay open); then ONE octopus commit [that commit or the tip, every merged head in the list's order] whose tree adds the
// merged files. Each message is "Land <K> proofs" (plus " by our commit") and one line "Land <step> (#<pr>) by <login>" per
// entry, all from the list's shape-checked fields, nothing of any head's text.
// (ogchecker-1's OCTOPUS cases, 18:51Z, to pnp-red's bar) a path, a pull request or a STEP named twice in one list: every
// such entry is left out (value files too: the driver claims one family at a time, so a step twice is never expected).
const sameStep = (a, b) => a.step === b.step;
export function buildOctopus(git, list, heads, tip0, names, memo, dir) {
  const own = {};
  for (const e of list) {
    const key = `${e.pr} ${heads[e.pr]}`;
    if (!memo.own.has(key)) {
      try { memo.own.set(key, checkOwn(git, e, heads[e.pr], names)); }
      catch (err) { if (!(err instanceof LeftOut)) throw err; memo.own.set(key, { why: err.message }); }
    }
    own[e.pr] = memo.own.get(key);
  }
  const { results, landed } = judgeOnTip(git, list, own, tip0);
  if (!landed.length) return { tip: tip0, results };
  return buildOctopusCommits(git, own, landed, tip0, dir, results);
}
// Every rule that reads main's TIP (and the list's collisions), for verdicts `own` ({ why } | { parent?, ours? }) computed once a
// run: shared by the octopus and CONTAIN. Returns the per-entry results and the entries that land, in the list's order.
export function judgeOnTip(git, list, own, tip0) {
  const twice = (e) => list.some((x) => x !== e && (x.pr === e.pr || x.path === e.path)) ? 'the list names this path or pull request twice'
    : list.some((x) => x !== e && sameStep(x, e)) ? 'the list names this step twice' : null;
  const ok = list.filter((e) => !own[e.pr].why && !twice(e));
  const parentsOn = onMain(git, ok.map((e) => own[e.pr].parent).filter(Boolean), tip0);   // (BATCH-FROM-BLOBS) an entry from the file bytes has none
  const onTip = new Set(ok.length ? git(['ls-tree', '--name-only', '-z', tip0, '--', ...new Set(ok.map((e) => e.path))]).split('\0').filter(Boolean) : []);
  // (pnp-red condition c) A FILE/FOLDER CLASH leaves that ONE entry out, never the batch: a folder on the entry's way that is
  // a file on the tip, or another entry of the list that would sit under this path as a folder.
  const dirsOf = (p) => p.split('/').slice(0, -1).map((_, i, a) => a.slice(0, i + 1).join('/'));
  const dirs = [...new Set(ok.flatMap((e) => dirsOf(e.path)))];
  const kind = {};
  if (dirs.length) git(['cat-file', '--batch-check=%(objecttype)'], { input: dirs.map((d) => `${tip0}:${d}\n`).join('') }).split('\n').forEach((t, i) => { kind[dirs[i]] = t.trim(); });
  const clash = (e) => dirsOf(e.path).some((d) => kind[d] && kind[d] !== 'tree' && !kind[d].endsWith('missing')) || ok.some((x) => x !== e && x.path.startsWith(`${e.path}/`));
  const results = [];
  const landed = [];
  for (const e of list) {
    try {
      if (twice(e)) out(twice(e));
      const o = own[e.pr];
      if (o.why) out(o.why);
      if (o.parent !== undefined && !parentsOn.has(o.parent)) out("the head's parent is not on main");
      if (onTip.has(e.path)) out('the path already exists on main');
      if (clash(e)) out('the path clashes with a file or folder on main');
      if (landed.length >= MAX_PARENTS) out(`the batch is full: at most ${MAX_PARENTS} heads land in one push`);
      landed.push(e);
      results.push(o.ours ? { pr: e.pr, landed: true, ours: o.ours } : { pr: e.pr, landed: true });
    } catch (err) {
      if (!(err instanceof LeftOut)) throw err;
      results.push({ pr: e.pr, landed: false, why: err.message });
    }
  }
  return { results, landed };
}
function buildOctopusCommits(git, own, landed, tip0, dir, results) {
  const ours = landed.filter((e) => own[e.pr].ours), merged = landed.filter((e) => !own[e.pr].ours);
  const idx = { GIT_INDEX_FILE: join(resolve(dir), 'land-index') };
  const fileLine = (e) => `:000000 100644 ${'0'.repeat(40)} ${e.blob} A\t${e.path}`;
  const line = (e) => `Land ${e.step} (#${e.pr}) by ${e.login}`;
  // Adds `es` to the index and writes the tree; it must differ from the old tip's by exactly every file added so far.
  const so = [];
  const addAndWrite = (es) => {
    git(['update-index', '--add', '--index-info'], { env: idx, input: es.map((e) => `100644 ${e.blob}\t${e.path}\n`).join('') });
    const tree = git(['write-tree', '--missing-ok'], { env: idx });
    so.push(...es);
    const got = git(['diff-tree', '-r', '--no-renames', '--raw', '--full-index', `${tip0}^{tree}`, tree]).split('\n').filter(Boolean).sort();
    if (JSON.stringify(so.map(fileLine).sort()) !== JSON.stringify(got)) throw new Error('the new main differs from the old by more than the landed files: nothing is pushed');
    return tree;
  };
  let tip = tip0;
  try {
    git(['read-tree', tip0], { env: idx });
    if (ours.length) tip = git(['commit-tree', addAndWrite(ours), '-p', tip, '-m', ours.length === 1 ? line(ours[0]) : `Land ${ours.length} proofs by our commit\n\n${ours.map(line).join('\n')}`], { env: IDENT });
    if (merged.length) tip = git(['commit-tree', addAndWrite(merged), '-p', tip, ...merged.flatMap((e) => ['-p', e.head]), '-m', `Land ${merged.length} proofs\n\n${merged.map(line).join('\n')}`], { env: IDENT });
  } finally { rmSync(idx.GIT_INDEX_FILE, { force: true }); }
  // Before any push, once more on the commit itself: the new tip's tree against the old tip is exactly the landed files.
  const got = git(['diff-tree', '-r', '--no-renames', '--raw', '--full-index', `${tip0}^{tree}`, `${tip}^{tree}`]).split('\n').filter(Boolean).sort();
  if (JSON.stringify(landed.map(fileLine).sort()) !== JSON.stringify(got)) throw new Error('the new main differs from the old by more than the landed files: nothing is pushed');
  return { tip, results };
}

// THE WHOLE-COMMIT GUARD's comparison: the new tip's tree against the old tip's is exactly `entries`' files, each as listed.
export function landedDiffOk(git, tip0, tip, entries) {
  const want = entries.map((e) => `:000000 100644 ${'0'.repeat(40)} ${e.blob} A\t${e.path}`).sort();
  const got = git(['diff-tree', '-r', '--no-renames', '--raw', '--full-index', `${tip0}^{tree}`, `${tip}^{tree}`]).split('\n').filter(Boolean).sort();
  return JSON.stringify(want) === JSON.stringify(got);
}

// Before the push a head is only 'in the chain'; 'landed' is said only after the push went through (red team, 20:46Z).
export function report(results, pushed = false) {
  return results.map((r) => (r.landed ? `${pushed ? 'landed' : 'in the chain'} #${r.pr}${r.ours ? (pushed ? ' by our commit: its pull request stays open' : ' by our commit') : ''}` : `left out #${r.pr}: ${r.why}`)).join('\n');
}

// The job: fetch, build, push (never forced), rebuild once on a moved main.
export function apiParents(repo, auth) {
  // The head's parents, read through the API with the job's own token (a read; no write).
  if (!SHA_RE.test('0'.repeat(40)) || !/^[A-Za-z0-9-]+\/[A-Za-z0-9._-]+$/.test(String(repo))) throw new Error('no plain repository name');
  return (sha) => {
    if (!SHA_RE.test(sha)) throw new Error('no plain sha');
    // The token goes to curl on its standard input (-H @-), never on its command line.
    const outp = execFileSync('curl', ['-sS', '--fail', '--max-time', '20', '-H', 'Accept: application/vnd.github+json', '-H', '@-', `https://api.github.com/repos/${repo}/commits/${sha}`], { input: `Authorization: Bearer ${auth}\n`, encoding: 'utf8', env: { PATH: '/usr/bin:/bin' }, maxBuffer: 4 << 20 });
    return JSON.parse(outp).parents.map((p) => p.sha);
  };
}

// The same read for MANY heads (30 Nov, the drain): one GraphQL query per 100 heads, the job's App token on curl's
// standard input as before; the query carries only 40-hex names. Returns { sha: parents } for the heads it read; a
// head it could not read is absent (the caller treats it as unreadable, as a failed single read was).
export const PARENTS_CHUNK = 100;
export function apiParentsMany(repo, auth) {
  const m = /^([A-Za-z0-9-]+)\/([A-Za-z0-9._-]+)$/.exec(String(repo));
  if (!m) throw new Error('no plain repository name');
  return (shas) => {
    const got = {};
    for (let i = 0; i < shas.length; i += PARENTS_CHUNK) {
      const part = shas.slice(i, i + PARENTS_CHUNK);
      if (!part.every((s) => SHA_RE.test(s))) throw new Error('no plain sha');
      const q = `query{repository(owner:"${m[1]}",name:"${m[2]}"){${part.map((s, k) => `c${k}:object(oid:"${s}"){...on Commit{parents(first:2){nodes{oid}}}}`).join(' ')}}}`;
      let data;
      try {
        const outp = execFileSync('curl', ['-sS', '--fail', '--max-time', '60', '-H', 'Accept: application/vnd.github+json', '-H', '@-', '--data-binary', JSON.stringify({ query: q }), 'https://api.github.com/graphql'], { input: `Authorization: Bearer ${auth}\n`, encoding: 'utf8', env: { PATH: '/usr/bin:/bin' }, maxBuffer: 8 << 20 });
        data = JSON.parse(outp).data?.repository;
      } catch { data = null; }
      if (!data) continue;
      part.forEach((s, k) => { const nodes = data[`c${k}`]?.parents?.nodes; if (Array.isArray(nodes)) got[s] = nodes.map((p) => p.oid); });
    }
    return got;
  };
}

// THE HEADS, READ IN BATCHES (30 Nov, the drain): the same reads and the same per-head results as the one-by-one reader
// it replaces, for 500 heads inside the job's time: parents read once per sha (cached across retries, a commit's parents
// never change); then ONE ls-remote for every pull request still in; then the listed commits fetched FETCH_CHUNK at a
// time by hash, and a chunk that fails or is slow is fetched again one head at a time with the old 30-second bound, so a
// bad head costs only itself. A head is still fetched only after its parent is shown on main and its pull request head
// is read as the listed commit; a head that moved is never fetched.
export const FETCH_CHUNK = 25;
// With a `memo` (the octopus): the parents are checked against the tip in one walk (onMain), and on a rebuild a
// head whose pull request still reads as the commit already fetched in this run is NOT fetched again. The ls-remote
// still runs every attempt, so a head that moved meanwhile is still left out as moved.
export function readHeads(git, list, tip0, parents, memo) {
  const heads = {};
  const want = [];
  const single = (p) => Array.isArray(p) && p.length === 1 && SHA_RE.test(p[0]);
  const on = memo ? onMain(git, list.map((e) => parents[e.head]).filter(single).map((p) => p[0]), tip0) : null;
  for (const e of list) {
    const p = parents[e.head];
    if (!Array.isArray(p)) { heads[e.pr] = 'unreadable'; continue; }
    if (!single(p) || !(on ? on.has(p[0]) : git.ok(['merge-base', '--is-ancestor', p[0], tip0]))) { heads[e.pr] = 'not one commit on main'; continue; }
    want.push(e);
  }
  const current = {};
  if (want.length) {
    try {
      for (const l of git(['ls-remote', 'origin', ...new Set(want.map((e) => `refs/pull/${e.pr}/head`))], { timeout: 120000 }).split('\n')) {
        const [sha, ref] = l.split('\t');
        const n = /^refs\/pull\/([0-9]+)\/head$/.exec(ref || '');
        if (n) current[n[1]] = (sha || '').trim();
      }
    } catch { /* every head below reads as unreadable */ }
  }
  const get = [];
  for (const e of want) {
    const c = current[e.pr] ?? '';
    if (!SHA_RE.test(c)) { heads[e.pr] = 'unreadable'; continue; }
    if (c !== e.head) { heads[e.pr] = c; continue; }
    if (memo?.fetched.has(e.pr)) { heads[e.pr] = memo.fetched.get(e.pr); continue; }
    get.push(e);
  }
  // THE LIGHT STORE (30 Nov): a head is fetched with the same blob:none filter as main (so object checking, which is on,
  // never asks for the files of main its tree names), and then its ONE listed file is fetched by hash. A head whose
  // fetch or whose file's fetch fails or is slow is left out as before; nothing else is ever read lazily. The file
  // fetched is the one the head ITSELF adds (read from its tree against its parent), never the listed hash, so a wrong
  // listed hash still meets checkHead's own reason and no object the head does not add is ever asked for.
  const fetch = (es, timeout) => git.ok(['fetch', '-q', '--no-tags', '--no-recurse-submodules', '--filter=blob:none', 'origin', ...es.map((e) => `+${e.head}:refs/land/pr/${e.pr}`)], { timeout });
  const added = (e) => {   // the one plain file the head adds, or null (checkHead then says why it is left out)
    const d = git(['diff-tree', '-r', '--no-renames', '--no-commit-id', '--raw', '--full-index', `${e.head}^1`, e.head]).split('\n').filter(Boolean);
    const m = d.length === 1 && /^:000000 100644 0{40} ([0-9a-f]{40}) A\t/.exec(d[0]);
    return m ? m[1] : null;
  };
  const fetchBlobs = (bs, timeout) => bs.length === 0 || git.ok(['fetch', '-q', '--no-tags', '--no-recurse-submodules', '--no-filter', '--no-write-fetch-head', 'origin', ...new Set(bs)], { timeout });
  stamp(`${get.length} heads to fetch in ${Math.ceil(get.length / FETCH_CHUNK)} chunks of at most ${FETCH_CHUNK}`);
  for (let i = 0; i < get.length; i += FETCH_CHUNK) {
    // MAIN AS COMMITS ONLY: the tree of each head's parent (shown on main above) first, the chunk in one call and, if
    // that fails, one by one under the 30-second bound; a head whose parent's tree cannot be fetched is left out as slow.
    const all = get.slice(i, i + FETCH_CHUNK);
    const okTrees = fetchTrees(git, all.map((e) => parents[e.head][0]), 30000 + 4000 * all.length);
    const part = all.filter((e) => okTrees || fetchTrees(git, [parents[e.head][0]], 30000) || ((heads[e.pr] = 'too large or too slow'), false));
    stamp(`chunk ${i / FETCH_CHUNK + 1}: parent trees of ${all.length} heads ${okTrees ? 'in one call' : 'one by one'}`);
    if (!part.length) continue;
    const okAll = fetch(part, 30000 + 4000 * part.length);
    stamp(`chunk ${i / FETCH_CHUNK + 1}: ${part.length} heads ${okAll ? 'in one call' : 'one by one'}`);
    const got = [];
    for (const e of part) {
      if (okAll || fetch([e], 30000)) { heads[e.pr] = git(['rev-parse', `refs/land/pr/${e.pr}`]); if (heads[e.pr] === e.head) got.push(e); }
      else heads[e.pr] = 'too large or too slow';
    }
    const blob = Object.fromEntries(got.map((e) => [e.pr, git.ok(['rev-parse', `${e.head}^1`]) ? added(e) : null]));
    const okBlobs = fetchBlobs(got.map((e) => blob[e.pr]).filter(Boolean), 30000 + 4000 * got.length);
    stamp(`chunk ${i / FETCH_CHUNK + 1}: files of ${got.length} heads ${okBlobs ? 'in one call' : 'one by one'}`);
    for (const e of got) {
      if (blob[e.pr] && !okBlobs && !fetchBlobs([blob[e.pr]], 30000)) { heads[e.pr] = 'too large or too slow'; continue; }
      if (git.ok(['rev-parse', `${e.head}^1`])) {
        const n = git(['rev-list', '--objects', '--missing=allow-promisor', `${e.head}^1..${e.head}`]).split('\n').filter(Boolean).length;
        if (n > 16) heads[e.pr] = 'too many objects';
      }
    }
    // What this attempt fetched and read, kept for a rebuild (the octopus): the head's sha or the reason.
    if (memo) for (const e of part) memo.fetched.set(e.pr, heads[e.pr]);
  }
  return heads;
}

// THE PUSH, RETRIED ON A FAST-FORWARD REFUSAL ONLY (red team, both seats, 25 Nov): main moves every few seconds while the
// squash path merges, so a chain built on one tip is often refused as not a fast-forward. The refusal is read from git's
// own machine status (`git push --porcelain`: flag "!", "[rejected]" with "fetch first" or "non-fast-forward"), never from
// a server's text; any other refusal is a FAULT at once. Each retry fetches main fresh, reads every head again and reruns
// EVERY check from the start against the new tip, so a head whose path a squash landing put on main meanwhile is LEFT OUT
// (back to the squash path), never pushed over. At most MAX_TRIES tries, a short random wait between, a total time bound
// well inside the job's twenty minutes; never a force. One line per attempt; "landed" only after the push that went through.
// The octopus reads every pull request head again too (one ls-remote), but fetches only a head that moved, and reuses
// each head's checkOwn verdict; the parent and the path are checked against the new tip, and the one tree is written anew.
export const MAX_TRIES = 10, TOTAL_MS = 5 * 60 * 1000;
export function pushStatus(out) {
  // 'pushed' | 'fast-forward' | 'other', from the porcelain status line of refs/heads/main.
  const line = String(out || '').split('\n').find((l) => l.split('\t')[1]?.endsWith(':refs/heads/main'));
  if (!line) return 'other';
  const [flag, , summary = ''] = line.split('\t');
  if ([' ', '+', '*', '='].includes(flag)) return 'pushed';
  if (flag === '!' && /^\[rejected\] \((fetch first|non-fast-forward)\)$/.test(summary.trim())) return 'fast-forward';
  return 'other';
}
// THE KIND OF ANOTHER REFUSAL, AS DATA (operator, 25 Nov, after run 45708355672): the porcelain flag and summary of the
// line for refs/heads/main, through a strict filter (letters, digits, space and ( ) [ ] . , : -, at most 120 characters).
// It is printed so the kind can be seen; nothing in this file decides anything from it.
export function pushKind(out) {
  const line = String(out || '').split('\n').find((l) => l.split('\t')[1]?.endsWith(':refs/heads/main'));
  if (!line) return 'no status line for main';
  const [flag, , summary = ''] = line.split('\t');
  // git's one-character flag is named (the filter keeps no "!"); the summary passes the filter.
  const name = { ' ': 'ok', '+': 'forced', '*': 'new', '=': 'up to date', '-': 'deleted', '!': 'refused' }[flag] ?? 'unknown';
  return `flag ${name}, summary ${summary}`.replace(/[^A-Za-z0-9 ()[\].,:-]/g, '').slice(0, 120);
}
// A REMOTE REJECTION RETRIED ONLY IF MAIN MOVED, PREPARED AND OFF (operator, 25 Nov; for the red team): git's own status
// word "[remote rejected]" (flag "!"; the reason in brackets after it is the server's and is never read), and then OUR
// fact, read from git: after a fresh fetch, main's tip is not the tip this attempt was built on. Main did not move: a
// FAULT at once. OFF until the red team rules on the kind.
// (PUSH-RACE, 1 Dec, drain-eng; run 46612002975, the first no-pause batch, 297 rows, FAULT with 0 landed: attempt 1 refused as not a
// fast-forward, attempt 2 "[remote rejected] (cannot lock ref refs/heads/main: is at ... but expected ...)", another pusher's
// update racing ours, and the switch was off so that refusal was a FAULT) ON, with at most SEVEN such retries a run (eight tries):
// with eleven lanes and the landers pushing, a lost race is the normal case. The rule is the red team's as built: retried only when
// a fresh fetch shows main MOVED since this attempt's tip (main still: a FAULT at once); each retry rebuilds on the new tip and every
// check reruns; the random wait between tries, the ten-try and five-minute bounds stand; never a force.
export const RETRY_REMOTE_REJECTED_IF_MAIN_MOVED = true, MAX_REMOTE_RETRIES = 7;
export function remoteRejected(out) {
  const line = String(out || '').split('\n').find((l) => l.split('\t')[1]?.endsWith(':refs/heads/main'));
  if (!line) return false;
  const [flag, , summary = ''] = line.split('\t');
  return flag === '!' && summary.trim().startsWith('[remote rejected]');
}
// The bare store, partial (the light fetch): origin promises the files main's history names; no default filter is set, so a
// head's fetch is whole.
export function openStore(dir, auth, remote) {
  const git = gitIn(dir, auth);
  git(['init', '-q', '--bare', '.']);
  git(['remote', 'add', 'origin', remote]);
  for (const [k, v] of [['core.repositoryformatversion', '1'], ['extensions.partialClone', 'origin'], ['remote.origin.promisor', 'true']]) git(['config', k, v]);
  return git;
}
// (30 Nov 00:2xZ) main's first fetch into the empty store is the whole repository (80,000+ files): the default 120 s
// limit killed trial five at exactly 120 s ('spawnSync git ETIMEDOUT'), with fifty heads chosen and none read yet. Ten minutes,
// inside the job's own limit; a later fetch of main (a retry) is small.
// (LAND-FAST) Commits only (tree:0: 10 s measured against 319 s), then the tip's own tree, whole; no tree is a FAULT.
export function fetchMainOf(git) {
  git(['fetch', '-q', '--no-tags', '--no-recurse-submodules', '--filter=tree:0', 'origin', '+refs/heads/main:refs/land/main'], { timeout: 600000 });
  const tip = git(['rev-parse', 'refs/land/main']);
  if (!fetchTrees(git, [tip], 120000)) throw new Error("main's tree could not be fetched: nothing landed");
  return tip;
}
const pause = (ms) => Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
export function run({ dir, remote, listJson, extraNames, auth, parentsOf, parentsOfMany, pullsOfMany, log = console.log, beforePush = () => {}, maxTries = MAX_TRIES, totalMs = TOTAL_MS, waitMs = () => 500 + Math.floor(Math.random() * 2500), retryRemoteRejected = RETRY_REMOTE_REJECTED_IF_MAIN_MOVED, shape = SHAPE, testTamper, ourCommit: allowOurs = OUR_COMMIT, repo, host }) {
  if (shape === CONTAIN) return runContain({ dir, remote, listJson, extraNames, auth, repo, host, log, beforePush, maxTries, totalMs, waitMs });
  if (!SHAPES.includes(shape)) throw new Error('no such shape of landing');
  ourCommit = (allowOurs === true && process.env.LAND_TEST_FILE_TRANSPORT === '1') || ourCommitSwitch() ? true : OUR_COMMIT;   // the suite, or the switch
  const list = parseList(listJson);
  // The octopus keeps, across attempts, what never reads main's tip: the fetched heads and checkOwn's verdicts.
  const memo = shape === 'chain' ? undefined : { fetched: new Map(), own: new Map() };
  if (shape === 'blobs' && !ourCommit) throw new Error('the blobs shape lands by our commit only: it needs the switch LAND_OUR_COMMIT');
  const names = reserved(extraNames);
  const git = openStore(dir, auth, remote);
  const fetchMain = () => fetchMainOf(git);
  T0 = Date.now(); stamp(`run: ${list.length} entries, shape ${shape}`);
  let tip0 = fetchMain();
  stamp(`main fetched as commits, and its tip tree (${tip0.slice(0, 10)})`);
  const began = Date.now(); let remoteRetries = 0;
  // A head is fetched only after its parent, read through the API, is shown to be on main: such a head brings one
  // commit, its trees and one file. A fetch that fails or takes over 30 seconds leaves that entry out (red team, 20:13Z).
  // The reads are batched (readHeads above); parents are read once per sha for the whole run.
  const many = parentsOfMany ?? ((shas) => Object.fromEntries(shas.map((s) => { try { return [s, parentsOf(s)]; } catch { return [s, null]; } })));
  const parents = {};
  const readParents = () => {
    const need = [...new Set(list.map((e) => e.head))].filter((s) => !Array.isArray(parents[s]));
    if (!need.length) return;
    let got; try { got = many(need) || {}; } catch { got = {}; }
    for (const s of need) if (Array.isArray(got[s])) parents[s] = got[s];
  };
  for (let attempt = 1; ; attempt++) {
    if (attempt > 1) tip0 = fetchMain();   // a fresh main, then every head and every check again, from the start
    let heads;
    if (shape === 'blobs') {   // (BATCH-FROM-BLOBS) no head fetched. The pulls read and the files are taken ONCE a run (a dry run measured
      // 20 to 26 s for the read of 300 against main moving every ~5 s): a retry on a moved main re-checks only what reads the tip (the
      // path on main, a clash, the tree), in about a second. What lands is the listed blob, which never changes; no head enters main.
      const own = memo.blobsOwn ?? (memo.blobsOwn = readBlobs(git, list, (pullsOfMany ?? (() => ({})))(list)));
      heads = Object.fromEntries(list.map((e) => [e.pr, `blobs ${attempt}`]));
      for (const e of list) memo.own.set(`${e.pr} blobs ${attempt}`, own[e.pr]);
    } else {
    readParents();
    stamp(`attempt ${attempt}: parents read`);
    heads = readHeads(git, list, tip0, parents, memo);
    }
    stamp(`attempt ${attempt}: heads read`);
    let { tip, results } = memo ? buildOctopus(git, list, heads, tip0, names, memo, dir) : buildChain(git, list, heads, tip0, names);
    // A refusal after this point carries every row, none landed, each saying so (ogchecker-1's case 7).
    const refused = (msg) => { const e = new Error(msg); e.results = results.map((r) => ({ pr: r.pr, landed: false, why: r.landed ? `the push was refused: ${msg}` : r.why })); return e; };
    // The suite's hook (LAND_TEST_FILE_TRANSPORT only): a commit it returns replaces the built tip, so the guard below is forced.
    if (testTamper && process.env.LAND_TEST_FILE_TRANSPORT === '1') { const t = testTamper({ git, tip0, tip }); if (t) tip = t; }
    // THE WHOLE-COMMIT GUARD, in run() for both shapes, on the very commit to be pushed: new tip vs old tip is exactly the
    // landed rows' files (each listed path with its listed blob), or nothing is pushed.
    if (results.some((r) => r.landed) && !landedDiffOk(git, tip0, tip, results.filter((r) => r.landed).map((r) => list.find((e) => e.pr === r.pr)))) throw refused('the new main differs from the old by more than the landed files: nothing is pushed');
    // Each entry's line is printed BEFORE the push, so a refused push still shows what was judged (rehearsal 1).
    stamp(`attempt ${attempt}: built and checked`);
    log(report(results));
    if (!results.some((r) => r.landed)) { log(`attempt ${attempt}: tip ${tip0.slice(0, 10)}: nothing in the chain`); log('nothing to land: no push'); return results; }
    beforePush(attempt);
    const { out } = git.out(['push', '--porcelain', 'origin', `${tip}:refs/heads/main`]);
    stamp(`attempt ${attempt}: push answered`);
    const st = pushStatus(out);
    log(`attempt ${attempt}: tip ${tip0.slice(0, 10)}: ${st === 'pushed' ? 'pushed' : st === 'fast-forward' ? 'refused, not a fast-forward' : 'refused, another kind'}`);
    if (st === 'pushed') { log('pushed: these heads are on main'); log(report(results.filter((r) => r.landed), true)); return results; }
    if (st === 'other') log(`attempt ${attempt}: the refusal's kind (data, not acted on): ${pushKind(out)}`);
    if (st === 'other' && retryRemoteRejected && remoteRejected(out)) {
      const now = fetchMain();
      log(`attempt ${attempt}: main ${now === tip0 ? 'did not move' : 'moved'} since this attempt's tip`);
      if (now === tip0) throw refused('the push was refused by the remote and main did not move: nothing landed, nothing forced');
      if (++remoteRetries > MAX_REMOTE_RETRIES) throw refused(`the push was refused by the remote ${remoteRetries} times while main moved: nothing landed, nothing forced`);
    } else if (st !== 'fast-forward') throw refused('the push was refused, not as a fast-forward: nothing landed, nothing forced');
    if (attempt >= maxTries || Date.now() - began >= totalMs) throw refused(`the push was refused as not a fast-forward${retryRemoteRejected ? ' or by the remote while main moved' : ''} ${attempt} times: nothing landed, nothing forced`);
    pause(waitMs());
  }
}

// CONTAIN (1 Dec, drain-eng; Lior: full force toward 150+ pull requests a minute). Like 'blobs', NO HEAD IS FETCHED WHOLE and the run
// is off unless the repository variable LAND_SHAPE says 'contain' (it is not in SHAPES: the default shape and its constants stand).
// Unlike 'blobs', the heads ARE parents of the landing commit, so the host marks each pull request merged by containment, as the
// octopus does, and nothing is closed. It is independent of LAND_OUR_COMMIT: a refused commit text leaves the entry out.
//  1. ONE pulls read (apiPullsMany with parents: the five comparisons of 'blobs', plus the head's parents and the blob's size):
//     the head must be ONE commit with ONE parent, the file within the limit.
//  2. The surviving head COMMITS alone, in one fetch (tree:0, depth 1, no "have"; no tree, no file): each raw commit passes
//     checkCommitText, and its one parent is the parent the host named. Done once a run, as the pulls read.
//  3. Every tip rule of the octopus (judgeOnTip: the list's collisions, the parent on main, the path on main, a clash, the cap).
//  4. The tree and the commit are WRITTEN BY THE HOST (git data API, the App token): the tip's tree plus the listed blobs, and one
//     commit "Land N proofs" with parents [tip, ...heads in the list's order, once each]. No head content is fetched for it.
//  5. THE WHOLE-COMMIT GUARD, kept: the new commit is fetched with its trees (no files) and must be exactly our tree and parents,
//     and its tree against the tip's exactly the landed files (landedDiffOk), else nothing is pushed.
//  6. The ONE write to a ref: main moved forward to the new commit, never forced. A refusal while main MOVED (read back) is a retry
//     from step 3 on the new tip, inside MAX_TRIES and TOTAL_MS with the same random wait; main still is a FAULT.
//  7. Then the merged marks are read (GraphQL, 100 a call, split on a failed call) for at most CONTAIN_MERGED_MS, and stamped.
// Every call to the host goes through containCall's allow-list, refused before it is sent.
export const CONTAIN = 'contain', CONTAIN_MERGED_MS = 60000, MERGED_CHUNK = 100;
// GraphQL text outside its string literals (the only spliced values are quoted paths and shas): no mutation is ever sent.
const isQuery = (q) => typeof q === 'string' && q.startsWith('query{') && !/mutation|subscription/i.test(q.replace(/"[^"]*"/g, '""'));
export function containCall(repo, host) {
  if (!/^[A-Za-z0-9-]+\/[A-Za-z0-9._-]+$/.test(String(repo))) throw new Error('no plain repository name');
  const r = `/repos/${repo}/git/`;
  return (method, path, body) => {
    const ok = (method === 'POST' && path === '/graphql' && isQuery(body?.query))
      || (method === 'GET' && (path === `${r}ref/heads/main` || (path.startsWith(`${r}commits/`) && SHA_RE.test(path.slice(r.length + 8)))))
      || (method === 'POST' && (path === `${r}trees` || path === `${r}commits`))
      || (method === 'PATCH' && path === `${r}refs/heads/main` && body?.force === false && Object.keys(body).length === 2 && SHA_RE.test(body.sha ?? ''));
    if (!ok) throw new Error(`the contain shape refuses the call ${String(method)} ${String(path)}: nothing sent`);
    const a = host(method, path, body);
    return { status: Number(a?.status) || 0, json: a?.json ?? null };
  };
}
// The host as curl, the token on curl's standard input (-H @-), never on its command line; the body in a file of the store.
export function apiHost(auth, dir) {
  return (method, path, body) => {
    const file = join(resolve(dir), 'api-body.json');
    const args = ['-sS', '--max-time', '60', '-X', method, '-H', 'Accept: application/vnd.github+json', '-H', 'X-GitHub-Api-Version: 2022-11-28', '-H', '@-', '-w', '\n%{http_code}'];
    try {
      if (body !== undefined) { writeFileSync(file, JSON.stringify(body)); args.push('-H', 'Content-Type: application/json', '--data-binary', `@${file}`); }
      const o = execFileSync('curl', [...args, `https://api.github.com${path}`], { input: `Authorization: Bearer ${auth}\n`, encoding: 'utf8', env: { PATH: '/usr/bin:/bin' }, maxBuffer: 16 << 20 });
      const cut = o.lastIndexOf('\n'); let json = null;
      try { json = JSON.parse(o.slice(0, cut)); } catch { /* no body read */ }
      return { status: Number(o.slice(cut + 1)), json };
    } catch { return { status: 0, json: null }; } finally { rmSync(file, { force: true }); }
  };
}
const commitHead = (raw) => { const h = raw.slice(0, raw.indexOf('\n\n')); return { tree: /^tree ([0-9a-f]{40})$/m.exec(h)?.[1], parents: [...h.matchAll(/^parent ([0-9a-f]{40})$/gm)].map((x) => x[1]) }; };
export function runContain({ dir, remote, listJson, extraNames, auth, repo, host, log = console.log, beforePush = () => {}, maxTries = MAX_TRIES, totalMs = TOTAL_MS, waitMs = () => 500 + Math.floor(Math.random() * 2500), mergedMs = CONTAIN_MERGED_MS, pollMs = 2000 }) {
  const list = parseList(listJson);
  const names = reserved(extraNames);
  const call = containCall(repo, host ?? apiHost(auth, dir));
  const [owner, name] = String(repo).split('/'), r = `/repos/${repo}/git/`;
  const graph = (q) => { const a = call('POST', '/graphql', { query: q }); return a.status === 200 ? a.json?.data?.repository || null : null; };
  const git = openStore(dir, auth, remote);
  T0 = Date.now(); stamp(`run: ${list.length} entries, shape ${CONTAIN}`);
  let tip0 = fetchMainOf(git);
  stamp(`main fetched as commits, and its tip tree (${tip0.slice(0, 10)})`);
  // 1. ONCE a run: the pulls read.
  const pulls = apiPullsMany(repo, auth, graph, { parents: true })(list);
  const own = {};
  const judge = (e, f) => { if (own[e.pr]?.why) return; try { f(); } catch (err) { if (!(err instanceof LeftOut)) throw err; own[e.pr] = { why: err.message }; } };
  for (const e of list) judge(e, () => {
    const p = pulls[e.pr];
    pullVerdict(e, p);
    if (p.parentCount !== 1 || p.parents.length !== 1 || !SHA_RE.test(p.parents[0] ?? '')) out('the head is not one commit with one parent');
    if (!(Number.isInteger(p.size) && p.size <= MAX_BYTES)) out('the added file is larger than the limit');
    own[e.pr] = { parent: p.parents[0] };
  });
  // 2. ONCE a run: the head commits alone (a head the store already holds is a commit of main and is not fetched).
  const want = [...new Set(list.filter((e) => !own[e.pr].why).map((e) => e.head))].filter((h) => !git.ok(['cat-file', '-e', h]));
  const get = (hs, timeout) => hs.length === 0 || git.ok(['-c', 'protocol.version=2', '-c', 'fetch.negotiationAlgorithm=noop', 'fetch', '-q', '--no-tags', '--no-recurse-submodules', '--filter=tree:0', '--depth=1', '--no-write-fetch-head', 'origin', ...hs], { timeout });
  if (!get(want, 30000 + 200 * want.length)) for (const h of want) get([h], 30000);
  for (const e of list) judge(e, () => {
    if (!git.ok(['cat-file', '-e', `${e.head}^{commit}`])) out('the head could not be read');
    const raw = git(['cat-file', 'commit', e.head]);
    checkCommitText(raw, names);   // a refused message (OwnMessage) is a LeftOut too: the entry is left out, never rewritten here
    if (commitHead(raw).parents.join() !== own[e.pr].parent) out('the head is not one commit whose parent is on main');
  });
  stamp(`contain: ${list.filter((e) => !own[e.pr].why).length} of ${list.length} entries read, ${want.length} head commits fetched`);
  const began = Date.now();
  for (let attempt = 1; ; attempt++) {
    if (attempt > 1) tip0 = fetchMainOf(git);
    // 3. the tip rules, every attempt
    const { results, landed } = judgeOnTip(git, list, own, tip0);
    const refused = (msg) => { const e = new Error(msg); e.results = results.map((x) => ({ pr: x.pr, landed: false, why: x.landed ? `the push was refused: ${msg}` : x.why })); return e; };
    log(report(results));
    if (!landed.length) { log(`attempt ${attempt}: tip ${tip0.slice(0, 10)}: nothing in the chain`); log('nothing to land: no push'); return results; }
    // 4. the host writes the tree and the commit
    const heads = [...new Set(landed.map((e) => e.head))];
    const t = call('POST', `${r}trees`, { base_tree: git(['rev-parse', `${tip0}^{tree}`]), tree: landed.map((e) => ({ path: e.path, mode: '100644', type: 'blob', sha: e.blob })) });
    const tree = t.json?.sha;
    if (t.status !== 201 || !SHA_RE.test(tree ?? '')) throw refused(`the host did not write the tree (answer ${t.status}): nothing landed`);
    // (CONTAIN-IDENT, pnp-red's one change) author and committer are OUR identity, IDENT's (the one the driver's own-guard counts as ours),
    // sent on the write and checked on the commit read back below; never the App's default and never a contributor's
    const who = { name: IDENT.GIT_AUTHOR_NAME, email: IDENT.GIT_AUTHOR_EMAIL };
    const c = call('POST', `${r}commits`, { message: `Land ${landed.length} proofs`, tree, parents: [tip0, ...heads], author: who, committer: who });
    const tip = c.json?.sha;
    if (c.status !== 201 || !SHA_RE.test(tip ?? '')) throw refused(`the host did not write the commit (answer ${c.status}): nothing landed`);
    // 5. the guard, on the very commit the ref will name
    if (!git.ok(['fetch', '-q', '--no-tags', '--no-recurse-submodules', '--filter=blob:none', '--depth=1', '--no-write-fetch-head', 'origin', tip], { timeout: 120000 })) throw refused('the new commit could not be read back: nothing is pushed');
    const got = commitHead(git(['cat-file', 'commit', tip]));
    if (got.tree !== tree || got.parents.join() !== [tip0, ...heads].join()) throw refused('the new commit is not our tree on our parents: nothing is pushed');
    const raw = git(['cat-file', 'commit', tip]), mine = `${IDENT.GIT_AUTHOR_NAME} <${IDENT.GIT_AUTHOR_EMAIL}>`;
    const ident = (field) => (new RegExp(`^${field} (.*) \\d+ [+-]\\d{4}$`, 'm').exec(raw.split('\n\n')[0]) || [])[1];
    if (ident('author') !== mine || ident('committer') !== mine) throw refused('the new commit is not by our identity: nothing is pushed');
    if (!landedDiffOk(git, tip0, tip, landed)) throw refused('the new main differs from the old by more than the landed files: nothing is pushed');
    stamp(`attempt ${attempt}: built and checked`);
    beforePush(attempt);
    // 6. the one write to a ref; a refusal is judged by main READ BACK, never by the answer's text
    const u = call('PATCH', `${r}refs/heads/main`, { sha: tip, force: false });
    let st = u.status === 200 && u.json?.object?.sha === tip ? 'pushed' : null;
    if (!st) { const now = call('GET', `${r}ref/heads/main`); const sha = now.status === 200 ? now.json?.object?.sha ?? '' : ''; st = sha === tip ? 'pushed' : SHA_RE.test(sha) ? (sha !== tip0 ? 'moved' : 'still') : 'unread'; }
    stamp(`attempt ${attempt}: ref update answered ${u.status}`);
    log(`attempt ${attempt}: tip ${tip0.slice(0, 10)}: ${st === 'pushed' ? 'pushed' : st === 'moved' ? 'refused, not a fast-forward' : 'refused, another kind'}`);
    if (st === 'pushed') {
      log('pushed: these heads are on main'); log(report(results.filter((x) => x.landed), true));
      // 7. the host's merged marks, read (never written); a pull request not read merged is a stamp line, never a changed verdict
      const prs = [...new Set(landed.map((e) => e.pr))], t0 = Date.now(); let left = prs;
      for (;;) {
        const merged = new Set();
        readSplit(left, MERGED_CHUNK, 'merged read', (part) => graph(`query{repository(owner:"${owner}",name:"${name}"){${part.map((n, k) => `p${k}:pullRequest(number:${n}){merged}`).join(' ')}}}`),
          (part, data) => part.forEach((n, k) => { if (data[`p${k}`]?.merged === true) merged.add(n); }));
        left = left.filter((n) => !merged.has(n));
        if (!left.length || Date.now() - t0 >= mergedMs) break;
        pause(Math.min(pollMs, Math.max(0, mergedMs - (Date.now() - t0))));
      }
      const secs = ((Date.now() - t0) / 1000).toFixed(1);
      log(`contain: ${prs.length - left.length} of ${prs.length} landed pull requests read merged after ${secs} s`);
      for (const n of left) log(`contain: #${n} not read merged after ${secs} s`);
      return results;
    }
    if (st === 'still') throw refused('the ref update was refused and main did not move: nothing landed, nothing forced');
    if (st === 'unread') throw refused('the ref update was not confirmed and main could not be read back: nothing is said landed, nothing forced');
    if (attempt >= maxTries || Date.now() - began >= totalMs) throw refused(`the ref update was refused while main moved ${attempt} times: nothing landed, nothing forced`);
    pause(waitMs());
  }
}

// Run as a script, by REAL path (2026-11-26): the text comparison skipped run() silently when called through a
// symlinked path; now both sides are resolved, and a call naming this file that still is not main is a FAULT.
const ranAsScript = (url, argv1) => { if (!argv1) return false; try { return realpathSync(fileURLToPath(url)) === realpathSync(argv1); } catch { return false; } };
if (!ranAsScript(import.meta.url, process.argv[1]) && /(^|[\/\\])land-by-push\.mjs$/.test(process.argv[1] ?? '')) {
  console.log('FAULT: land-by-push was started but did not run (its own path and the called path differ); nothing landed');
  process.exit(3);
}
if (ranAsScript(import.meta.url, process.argv[1])) {
  try {
    run({ dir: process.env.LAND_DIR, remote: process.env.LAND_REMOTE, listJson: process.env.LAND_LIST, extraNames: process.env.LAND_RESERVED_NAMES, auth: process.env.LAND_TOKEN, parentsOf: apiParents(process.env.GITHUB_REPOSITORY, process.env.LAND_TOKEN), parentsOfMany: apiParentsMany(process.env.GITHUB_REPOSITORY, process.env.LAND_TOKEN), pullsOfMany: apiPullsMany(process.env.GITHUB_REPOSITORY, process.env.LAND_TOKEN), repo: process.env.GITHUB_REPOSITORY, shape: ['blobs', CONTAIN].includes(process.env.LAND_SHAPE) ? process.env.LAND_SHAPE : SHAPE });
    console.log('LAND OK');   // the fixed last line the workflow requires (2026-11-26): silence is never a pass
  } catch (err) {
    console.log(`FAULT: ${String(err.message).replace(/[^A-Za-z0-9 .,:;'()#_-]/g, '?').slice(0, 300)}`);
    process.exit(3);
  }
}
