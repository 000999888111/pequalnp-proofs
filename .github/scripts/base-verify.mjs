#!/usr/bin/env node
// THE PREPARED BASE (stage 2 of the judge's speed plan): its cache key, its MANIFEST, the check of a restored copy
// against both, and the sparse base tree's reads of the outside folder. Plain node, no dependencies. Used by
// .github/workflows/prepare-base.yml (on the default branch only: key, manifest, verify, project-only) and by both
// jobs of .github/workflows/authoritative.yml (key, snapshot, verify, on-tree, materialise). tests/prepared-base.test.sh
// runs every mode on local fixtures.
//
//   node base-verify.mjs key <base checkout>
//       The cache key: pnp-base-v1-<sha256 of the key material>. The material (printed first, one line each) is the
//       runner's OS, architecture and image, the base folder W, the pinned elan (ELAN_VERSION, ELAN_SHA256), and the
//       git entry (mode, object id, path) at HEAD of every base file the base build reads (KEYED below). Last line:
//       the key alone.
//   node base-verify.mjs manifest <key> <out file> <root>...
//       Writes the MANIFEST of the folders to be saved: a header naming the key and the roots, then one line per
//       entry, sorted by path bytes: `d <mode> - - <path>` or `f <mode> <size> <sha256> <path>` (path as JSON).
//       Refused (exit 1, nothing written): a symlink that is absolute or leaves its root, a device, pipe or socket, a name with a control character or a
//       backslash, a set-id or sticky bit, a group- or world-writable entry, an entry another account owns.
//   node base-verify.mjs verify <key> <manifest> <root>...
//       Lists the restored roots exactly as `manifest` does and compares the text BYTE FOR BYTE with the manifest,
//       whose header must name this key and these roots. Exit 0 and `BASE VERIFIED: <n> entries` only then; any
//       changed byte, missing, extra or retyped entry, symlink, mode change or other key: exit 1, `BASE UNVERIFIED: `.
//   node base-verify.mjs snapshot <out file> <dir> <excluded path>...
//       A listing (type, mode, size, sha256 or link target) of everything under <dir> but the excluded paths, written
//       to <out file>: taken before and after the restore, it shows that the restore wrote nothing else under W.
//   node base-verify.mjs project-only <lean dir>
//       The project's own build folder (<lean dir>/.lake/build) holds the outputs of CheckLemma and the definitions
//       root (PEqualNP.Defs, PEqualNP.Defs.*) and nothing else: the key covers exactly those sources.
//   node base-verify.mjs on-tree <base checkout> <path>
//       `present` or `absent`: is <path> an entry of the commit's tree (HEAD), whatever is checked out. Exit 2 on a
//       git failure. The sparse tree's existence test (a file not checked out is still on the commit).
//   node base-verify.mjs materialise <base checkout> listed <imports.json>
//   node base-verify.mjs materialise <base checkout> stem <R_ file path>
//       Checks out, from the commit, the outside files the guard will read (git sparse-checkout add; blobs fetched
//       then). `listed`: every listed module under PEqualNP.Outside that is on the tree, then, until nothing is new,
//       every PEqualNP.Outside.<...> name written anywhere in a file so checked out (a superset of what the guard's
//       closure reads: imports of an outside file are plain `import <name>` lines). `stem`: every entry of the
//       outside folder whose name starts with the reduction's stem and `_` (a superset of what the guard's number
//       check counts). Past MAX_MATERIALISE files checked out (or MAX_LOOKUPS names looked up) the WHOLE outside folder
//       is checked out instead: the guard then reads today's full tree, never a FAULT for size.
import { createHash } from 'node:crypto';
import { closeSync, lstatSync, openSync, readFileSync, readSync, readdirSync, readlinkSync, realpathSync, writeFileSync } from 'node:fs';
import { availableParallelism } from 'node:os';
import { join } from 'node:path';
import { execFileSync } from 'node:child_process';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';
import { fileURLToPath } from 'node:url';

// Every base file the base build (checklemma +Mathlib +PEqualNP.Defs) reads, and the files that say how it is made.
// prepare-base.yml's push filter names the same list (the test compares them). lakefile.lean is absent on main (the
// checker refuses it); were it added, its entry changes the key.
export const KEYED = [
  'lean/lean-toolchain', 'lean/lake-manifest.json', 'lean/lakefile.toml', 'lean/lakefile.lean', 'lean/CheckLemma.lean',
  'lean/PEqualNP/Defs.lean', 'lean/PEqualNP/Defs', 'tools/bin/lake', 'tools/build.sh',
  '.github/scripts/install-elan.sh', '.github/scripts/base-verify.mjs', '.github/workflows/prepare-base.yml',
];
export const KEY_RE = /^pnp-base-v1-[0-9a-f]{64}$/;
export const MAX_MATERIALISE = 256;
export const MAX_LOOKUPS = 4096;
const OUTSIDE_DIR = 'lean/PEqualNP/Outside';
const HEADER = 'PNP-BASE-MANIFEST v1';
const BAD_NAME = /[\u0000-\u001f\u007f\\]/;

class Unverified extends Error {}
const no = (why) => { throw new Unverified(why); };
const git = (base, args, opts = {}) => execFileSync('git', ['-C', base, ...args], { encoding: 'utf8', maxBuffer: 1 << 28, ...opts });

// ---- the key --------------------------------------------------------------------------------------------------
export function keyMaterial(base, env = process.env) {
  const need = (k) => { const v = env[k] ?? ''; if (!/^[A-Za-z0-9_.\/-]{1,128}$/.test(v)) no(`${k} is unset or malformed`); return v; };
  const lines = [
    'pnp-base-v1',
    `runner ${need('RUNNER_OS')} ${need('RUNNER_ARCH')} ${env.ImageOS && /^[A-Za-z0-9_.-]{1,64}$/.test(env.ImageOS) ? env.ImageOS : '-'}`,
    `W ${need('W')}`,
    `elan ${need('ELAN_VERSION')} ${need('ELAN_SHA256')}`,
  ];
  const tree = git(base, ['--literal-pathspecs', 'ls-tree', '-r', '--full-tree', 'HEAD', '--', ...KEYED]);
  for (const l of tree.split('\n')) if (l) lines.push(`tree ${l.replace('\t', ' ')}`);
  if (!lines.some((l) => l.endsWith(' lean/lean-toolchain')) || !lines.some((l) => l.endsWith(' lean/lake-manifest.json'))) no('the base tree has no lean-toolchain or lake-manifest.json');
  return lines.join('\n') + '\n';
}
export const keyOf = (material) => `pnp-base-v1-${createHash('sha256').update(material).digest('hex')}`;

// ---- listings ---------------------------------------------------------------------------------------------------
// Every entry under the roots (the roots themselves included), sorted by path bytes. strict: the manifest's rules.
function walk(roots, { strict, exclude = [] }) {
  const out = []; const ex = new Set(exclude); const uid = process.getuid?.();
  const visit = (p, root) => {
    if (ex.has(p)) return;
    if (BAD_NAME.test(p)) no(`a name with a control character or a backslash under ${JSON.stringify(roots[0]).slice(0, 200)}`);
    let st; try { st = lstatSync(p); } catch { no(`missing: ${JSON.stringify(p).slice(0, 300)}`); }
    const mode = (st.mode & 0o7777).toString(8).padStart(4, '0');
    if (strict && uid !== undefined && st.uid !== uid) no(`owned by another account: ${JSON.stringify(p).slice(0, 300)}`);
    if (st.isSymbolicLink()) {
      // A SYMLINK (the Lean toolchain ships them, e.g. lib/libLLVM.so -> libLLVM-23.so; prepare runs of 30 Nov) is kept
      // by the manifest's rules only when ALL hold (og-validate and pnp red, 30 Nov): it is not a root; its target, read
      // as RAW BYTES, is valid UTF-8 with no control character or backslash, so the recorded text is the exact target;
      // the target is RELATIVE; and the link's PHYSICAL resolution (the C library's realpath, which follows every link
      // in the chain as the kernel does; Node's own realpath and path.resolve are lexical about '..') lies inside the
      // root's own canonical path. A target that does not resolve (missing, or a loop) is refused. The recorded target
      // is compared byte for byte by verify. Its own mode means nothing for a link (Linux reports 0777): '----'.
      let link;
      if (strict) {
        if (p === root) no(`a root is a symlink: ${JSON.stringify(p).slice(0, 300)}`);
        const raw = readlinkSync(p, { encoding: 'buffer' });
        link = raw.toString('utf8');
        if (!Buffer.from(link, 'utf8').equals(raw)) no(`a symlink whose target is not UTF-8: ${JSON.stringify(p).slice(0, 300)}`);
        if (link.startsWith('/') || BAD_NAME.test(link)) no(`a symlink whose target is absolute or malformed: ${JSON.stringify(p).slice(0, 300)}`);
        let real, realRoot;
        try { real = realpathSync.native(p); realRoot = realpathSync.native(root); }
        catch { no(`a symlink whose target does not resolve (missing, or a loop): ${JSON.stringify(p).slice(0, 300)}`); }
        if (!(real === realRoot || real.startsWith(realRoot + '/'))) no(`a symlink that points outside its root: ${JSON.stringify(p).slice(0, 300)}`);
      } else {
        link = readlinkSync(p);   // the snapshot's listing, as before (it compares two listings and judges nothing alone)
      }
      out.push({ p, t: 'l', mode: '----', size: '-', link });
      return;
    }
    if (strict) {
      if (st.mode & 0o7000) no(`a set-id or sticky bit (${mode}): ${JSON.stringify(p).slice(0, 300)}`);
      if (st.mode & 0o022) no(`writable by group or others (${mode}): ${JSON.stringify(p).slice(0, 300)}`);
    }
    if (st.isDirectory()) {
      out.push({ p, t: 'd', mode, size: '-' });
      for (const n of readdirSync(p, { encoding: 'buffer' })) {
        const s = n.toString('utf8');
        if (!Buffer.from(s, 'utf8').equals(n)) no(`a name that is not UTF-8 under ${JSON.stringify(p).slice(0, 300)}`);
        visit(join(p, s), root);
      }
    } else if (st.isFile()) {
      out.push({ p, t: 'f', mode, size: String(st.size) });
    } else no(`not a file or a folder: ${JSON.stringify(p).slice(0, 300)}`);
  };
  for (const r of roots) visit(r, r);
  out.sort((a, b) => Buffer.compare(Buffer.from(a.p), Buffer.from(b.p)));
  return out;
}

function hashFile(p) {
  const h = createHash('sha256'); const fd = openSync(p, 'r'); const buf = Buffer.allocUnsafe(1 << 22);
  try { for (;;) { const n = readSync(fd, buf, 0, buf.length, null); if (n <= 0) break; h.update(buf.subarray(0, n)); } } finally { closeSync(fd); }
  return h.digest('hex');
}

// The files are hashed on every core (worker threads); the order of the listing is kept.
async function hashAll(entries) {
  const files = entries.filter((e) => e.t === 'f');
  const n = Math.max(1, Math.min(8, availableParallelism(), Math.ceil(files.length / 64)));
  const parts = Array.from({ length: n }, () => []);
  files.forEach((e, i) => parts[i % n].push(e.p));
  const results = await Promise.all(parts.map((paths) => new Promise((resolve, reject) => {
    const w = new Worker(fileURLToPath(import.meta.url), { workerData: { paths } });
    w.once('message', resolve); w.once('error', reject);
    w.once('exit', (c) => { if (c !== 0) reject(new Error(`a hashing worker ended with ${c}`)); });
  })));
  const map = new Map(); results.forEach((r, i) => parts[i].forEach((p, j) => map.set(p, r[j])));
  for (const e of files) e.sha = map.get(e.p);
}

const lineOf = (e) => e.t === 'f' ? `f ${e.mode} ${e.size} ${e.sha} ${JSON.stringify(e.p)}`
  : e.t === 'd' ? `d ${e.mode} - - ${JSON.stringify(e.p)}` : `l ${e.mode} - ${JSON.stringify(e.link)} ${JSON.stringify(e.p)}`;

export async function listing(roots, opts) {
  const entries = walk(roots, opts);
  await hashAll(entries);
  return entries.map(lineOf).join('\n') + '\n';
}
const head = (key, roots) => `${HEADER}\nkey ${key}\n${roots.map((r) => `root ${JSON.stringify(r)}`).join('\n')}\n`;

export async function makeManifest(key, roots) {
  if (!KEY_RE.test(key)) no('the key is malformed');
  if (!roots.length || !roots.every((r) => r.startsWith('/'))) no('the roots must be absolute paths');
  return head(key, roots) + await listing(roots, { strict: true });
}

export async function verify(key, manifestPath, roots) {
  if (!KEY_RE.test(key)) no('the key is malformed');
  let st; try { st = lstatSync(manifestPath); } catch { no('no manifest was restored'); }
  if (!st.isFile() || st.size > (64 << 20)) no('the manifest is not a plain file of at most 64 MiB');
  const want = readFileSync(manifestPath, 'utf8');
  if (!want.startsWith(head(key, roots))) no('the manifest is not the key\'s (its header names another key or other roots)');
  const got = head(key, roots) + await listing(roots, { strict: true });
  if (got === want) return got.split('\n').length - 2 - roots.length - 1;
  const a = new Set(want.split('\n')), b = new Set(got.split('\n'));
  const onlyM = [...a].filter((l) => !b.has(l)), onlyT = [...b].filter((l) => !a.has(l));
  no(`the restored tree is not the manifest's: ${onlyM.length} manifest line(s) not on the tree, ${onlyT.length} tree line(s) not in the manifest; first: ${(onlyM[0] ?? onlyT[0] ?? '').slice(0, 300)}`);
}

// The project's own build folder: outputs of CheckLemma and of PEqualNP.Defs(.*) only.
export function projectOnly(leanDir) {
  const build = join(leanDir, '.lake', 'build');
  const ok = /^(bin\/checklemma(\.[A-Za-z0-9_]+)*|(lib\/lean|ir)\/(CheckLemma|PEqualNP\/Defs)(\/[A-Za-z0-9_]+)*(\.[A-Za-z0-9_]+)+)$/;
  const bad = [];
  for (const e of walk([build], { strict: false })) {
    if (e.t !== 'f') continue;
    const rel = e.p.slice(build.length + 1);
    if (!ok.test(rel)) bad.push(rel);
  }
  if (bad.length) no(`the project's build folder holds ${bad.length} file(s) that are not CheckLemma's or the definitions root's, first ${JSON.stringify(bad[0]).slice(0, 200)}`);
}

// ---- the sparse tree's reads of the outside folder -----------------------------------------------------------------
export function onTree(base, path) {
  const out = git(base, ['--literal-pathspecs', 'ls-tree', '--full-tree', '--name-only', '-z', 'HEAD', '--', path]);
  return out === `${path}\0` ? 'present' : 'absent';
}

const outsideChildren = (base) => git(base, ['ls-tree', '--full-tree', '--name-only', '-z', 'HEAD', '--', `${OUTSIDE_DIR}/`])
  .split('\0').filter(Boolean);
const addSparse = (base, paths) => { if (paths.length) git(base, ['sparse-checkout', 'add', ...paths.map((p) => `/${p}`)], { stdio: ['ignore', 'pipe', 'pipe'] }); };
const MODULE_OUTSIDE = /PEqualNP\.Outside(?:\.[A-Za-z_][A-Za-z0-9_]*)+/g;
const pathOf = (m) => `lean/${m.split('.').join('/')}.lean`;
const SAFE_PATH = /^lean\/PEqualNP\/Outside\/[A-Za-z0-9_]+(\/[A-Za-z0-9_]+)*\.lean$/;

// OVER THE LIMIT, TODAY'S TREE (og-validate-oncall, 30 Nov): the whole outside folder is checked out, so the guard
// reads exactly what it reads on today's full checkout. Never a FAULT for being large.
// Which of these paths are entries of the commit's tree: ONE git call for the whole round (not one per name).
export function presentOf(base, paths) {
  if (!paths.length) return [];
  const want = new Set(paths);
  const got = new Set(git(base, ['--literal-pathspecs', 'ls-tree', '--full-tree', '--name-only', '-z', 'HEAD', '--', ...paths]).split('\0'));
  return paths.filter((p) => want.has(p) && got.has(p));
}

export function materialiseWhole(base) {
  git(base, ['sparse-checkout', 'add', `/${OUTSIDE_DIR}/`], { stdio: ['ignore', 'pipe', 'pipe'] });
  if (!lstatSync(join(base, OUTSIDE_DIR)).isDirectory()) no('the whole outside folder was not checked out');
  return 'whole';
}

export function materialiseListed(base, listed) {
  if (!Array.isArray(listed)) no('the listed imports are not a list');
  // asked: every path looked up on the tree; present: the ones checked out. Only PRESENT files count toward the limit;
  // past either limit the whole folder is checked out (today's tree), never a FAULT.
  const asked = new Set(), present = new Set();
  // Round one: the listed modules under PEqualNP.Outside. Then: every such name written in a file just checked out.
  let names = listed.filter((m) => typeof m === 'string' && /^PEqualNP\.Outside(\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(m));
  for (;;) {
    const fresh = [...new Set(names.map(pathOf))].filter((p) => SAFE_PATH.test(p) && !asked.has(p));
    fresh.forEach((p) => asked.add(p));
    if (asked.size > MAX_LOOKUPS) return materialiseWhole(base);
    const on = presentOf(base, fresh);
    if (!on.length) break;
    on.forEach((p) => present.add(p));
    if (present.size > MAX_MATERIALISE) return materialiseWhole(base);
    addSparse(base, on);
    names = [];
    for (const p of on) {
      let st; try { st = lstatSync(join(base, p)); } catch { no(`${p} is on the tree but was not checked out`); }
      // Every prefix of every such name too (PEqualNP.Outside.L_x.thm names the module PEqualNP.Outside.L_x).
      if (st.isFile()) for (const x of readFileSync(join(base, p), 'latin1').match(MODULE_OUTSIDE) ?? []) {
        const parts = x.split('.'); for (let k = 3; k <= parts.length; k += 1) names.push(parts.slice(0, k).join('.'));
      }
    }
  }
  return [...present].sort();
}

export function materialiseStem(base, file) {
  const m = /^lean\/PEqualNP\/Outside\/(R_[a-z0-9_]+)_[1-9][0-9]{0,2}\.lean$/.exec(file ?? '');
  if (!m) no('the stem check is for a reduction file R_<gap>_<n>.lean only');
  const pre = `${OUTSIDE_DIR}/${m[1]}_`;
  const names = outsideChildren(base).filter((p) => p.startsWith(pre) && p.endsWith('.lean') && !p.slice(pre.length).includes('/'));
  if (names.length > MAX_MATERIALISE) return materialiseWhole(base);
  addSparse(base, names);
  for (const p of names) { try { lstatSync(join(base, p)); } catch { no(`${p} is on the tree but was not checked out`); } }
  return names;
}

// ---- the command line ------------------------------------------------------------------------------------------
async function main() {
  const [cmd, ...a] = process.argv.slice(2);
  try {
    if (cmd === 'key' && a.length === 1) {
      const mat = keyMaterial(a[0]); process.stdout.write(mat + keyOf(mat) + '\n');
    } else if (cmd === 'manifest' && a.length >= 3) {
      const text = await makeManifest(a[0], a.slice(2));
      writeFileSync(a[1], text, { mode: 0o644 });
      process.stdout.write(`MANIFEST WRITTEN: ${text.split('\n').length - 2 - (a.length - 2) - 1} entries\n`);
    } else if (cmd === 'verify' && a.length >= 3) {
      const n = await verify(a[0], a[1], a.slice(2));
      process.stdout.write(`BASE VERIFIED: ${n} entries\n`);
    } else if (cmd === 'snapshot' && a.length >= 2) {
      writeFileSync(a[0], await listing([a[1]], { strict: false, exclude: a.slice(2) }), { mode: 0o600 });
      process.stdout.write('snapshot written\n');
    } else if (cmd === 'project-only' && a.length === 1) {
      projectOnly(a[0]); process.stdout.write('the project build folder holds CheckLemma and the definitions root only\n');
    } else if (cmd === 'on-tree' && a.length === 2) {
      let r; try { r = onTree(a[0], a[1]); } catch { process.stdout.write('the commit\'s tree could not be read\n'); process.exit(2); }
      process.stdout.write(`${r}\n`);
    } else if (cmd === 'materialise' && a.length === 3 && (a[1] === 'listed' || a[1] === 'stem')) {
      const got = a[1] === 'listed' ? materialiseListed(a[0], JSON.parse(readFileSync(a[2], 'utf8'))) : materialiseStem(a[0], a[2]);
      process.stdout.write(got === 'whole' ? 'outside folder checked out whole from the commit (over the limit: today\'s tree)\n' : `outside files checked out from the commit for the guard: ${got.length}\n`);
    } else {
      process.stderr.write('usage: base-verify.mjs key|manifest|verify|snapshot|project-only|on-tree|materialise ... (see the header)\n');
      process.exit(3);
    }
  } catch (e) {
    if (!(e instanceof Unverified)) { process.stdout.write(`BASE UNVERIFIED: ${String(e?.message ?? e).split('\n')[0].slice(0, 300)}\n`); process.exit(1); }
    process.stdout.write(`BASE UNVERIFIED: ${e.message}\n`);
    process.exit(1);
  }
}

if (!isMainThread) {
  parentPort.postMessage(workerData.paths.map(hashFile));
} else if (process.argv[1] && realpathSync(fileURLToPath(import.meta.url)) === realpathSync(process.argv[1])) {
  await main();
}
