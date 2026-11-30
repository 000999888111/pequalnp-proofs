// THE LANDING APP'S OWN TOKEN FOR ONE BATCH PUSH (R-180/R-181, founder's yes 2026-11-30 06:42Z): the batch is pushed AS
// the landing App, so the one bypass on main names that App and nothing else. Standard library only (node:crypto and the
// built-in fetch): a job that holds the App's private key runs no code we did not write and read.
// IN: LAND_APP_ID (digits) and LAND_APP_KEY (the PEM private key), from the job's secrets, by environment only;
//     GITHUB_REPOSITORY (owner/name) from the runner.
// OUT: the installation token on stdout and nothing else: scoped to THIS ONE repository and to contents: write only.
// Every failure prints one fixed line to stderr (an HTTP status at most, never a body, a key or a token) and exits 3.
import { createSign } from 'node:crypto';

const fault = (why) => { process.stderr.write(`FAULT: land-app-token: ${why}\n`); process.exit(3); };
const id = process.env.LAND_APP_ID || '', key = process.env.LAND_APP_KEY || '', repo = process.env.GITHUB_REPOSITORY || '';
if (!/^[0-9]{1,12}$/.test(id)) fault('LAND_APP_ID is missing or not a number');
if (!/^-----BEGIN [A-Z ]*PRIVATE KEY-----/.test(key.trim())) fault('LAND_APP_KEY is missing or not a PEM private key');
const m = /^([A-Za-z0-9_.-]+)\/([A-Za-z0-9_.-]+)$/.exec(repo);
if (!m) fault('GITHUB_REPOSITORY is not owner/name');
const [, owner, name] = m;

const b64 = (x) => Buffer.from(x).toString('base64url');
const now = Math.floor(Date.now() / 1000);
const head = b64(JSON.stringify({ alg: 'RS256', typ: 'JWT' })), claims = b64(JSON.stringify({ iat: now - 60, exp: now + 540, iss: id }));
let jwt;
try { const s = createSign('RSA-SHA256'); s.update(`${head}.${claims}`); jwt = `${head}.${claims}.${s.sign(key).toString('base64url')}`; }
catch { fault('the key could not sign'); }

const API = 'https://api.github.com';
const hdr = { authorization: `Bearer ${jwt}`, accept: 'application/vnd.github+json', 'x-github-api-version': '2022-11-28', 'user-agent': 'land-by-push' };
async function call(path, init) {
  let r;
  try { r = await fetch(`${API}${path}`, { ...init, headers: { ...hdr, ...(init && init.headers) }, redirect: 'error', signal: AbortSignal.timeout(30000) }); }
  catch { fault(`${path.split('/')[1]} request failed`); }
  return r;
}
const r1 = await call(`/repos/${owner}/${name}/installation`);
if (r1.status !== 200) fault(`installation lookup answered ${r1.status}`);
const inst = (await r1.json().catch(() => ({}))).id;
if (!Number.isInteger(inst) || inst <= 0) fault('no installation id for this repository');
const r2 = await call(`/app/installations/${inst}/access_tokens`, { method: 'POST', headers: { 'content-type': 'application/json' },
  body: JSON.stringify({ repositories: [name], permissions: { contents: 'write' } }) });
if (r2.status !== 201) fault(`token mint answered ${r2.status}`);
const j = await r2.json().catch(() => ({}));
// The token must be exactly what was asked: this one repository, contents write, and no other write.
const perms = j.permissions || {};
const extra = Object.entries(perms).filter(([k, v]) => !(k === 'contents' && v === 'write') && !(k === 'metadata' && v === 'read'));
if (perms.contents !== 'write' || extra.length) fault('the minted token carries other permissions than contents: write');
if (!Array.isArray(j.repositories) || j.repositories.length !== 1 || j.repositories[0].full_name !== `${owner}/${name}`) fault('the minted token is not scoped to this one repository');
if (typeof j.token !== 'string' || !/^[A-Za-z0-9_.-]{20,4096}$/.test(j.token)) fault('the minted token has an unexpected form');
process.stdout.write(j.token);
