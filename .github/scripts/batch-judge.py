#!/usr/bin/env python3
# BATCH JUDGE, the stage-3 SPIKE (R-199, R-200, 30 Nov). Runs ONLY in .github/workflows/batch-judge.yml, on a GitHub
# runner, never on a machine of ours. It judges N pull requests in one runner by running the CHECK JOB OF
# authoritative.yml ITSELF, step by step, once per file: the step texts are read from authoritative.yml at this base
# and run verbatim (bash -e, as Actions runs a step with no shell named), so a change to that file is a change here
# with no copy to drift. Only three things differ from N single runs:
#   1. The base is prepared ONCE: steps 1 (refuse inputs, for the first entry), 2 (check out the base), 6 (install
#      the pinned Lean) and 7 (fetch Mathlib and build the trusted parts, with no listed base import) run once. Each
#      file then runs steps 1, 3, 4, 5, 7, 8, 9, 10, 11 (7 again, so its own listed base imports are built exactly as
#      in its single run; Mathlib and the definitions are already built, so lake replays nothing for them).
#   2. Between two files the per-file state is put back, then CHECKED put back (reset()): the in/, api/, head/,
#      aside and queue folders, the two output folders of the locked build, the judged file, the swap file, the
#      locked account (deleted, and its uid held by a placeholder account so the next file's `outsider` gets a NEW
#      uid), a fresh RUNNER_TEMP and fresh GITHUB_ENV, GITHUB_OUTPUT and step summary files. A file of the old
#      account left anywhere under the work folder, a process of it still alive, or a base tree that is not clean
#      stops the whole batch: every later file is a FAULT, never judged on a dirty runner. THE SHARED BASE git does
#      not see (the prepared lake tree, the pinned Lean, the node the checker copy comes from) is listed with every
#      entry's owner uid and hashed after prepare. Each file's base is listed again right after its own step 7 (its
#      TRUSTED base build, before any outside code); after the file nothing may be new, changed or gone against that
#      listing outside the two output folders, no entry may belong to the locked account, and only the step-7 extras
#      are then removed before the whole base must hash as after prepare (base_restore()). Any difference stops the
#      batch the same way AND marks every result of the batch so far TAINTED. Nothing unknown is ever deleted.
#   3. The verdict of each file is read from ITS OWN step summary file (written only by authoritative's verdict
#      step, in a folder of this account closed to every other one) and printed on one line of ours.
# Nothing from a pull request reaches this script but what the authoritative steps themselves read. The run
# credential reaches only the two steps that authoritative.yml gives it to (their env names GH_TOKEN).
# MODE: replay only. The batch's verdicts are compared with the single runs' (tools/batch-replay.py); nothing reads
# them as verdicts: the intake reads only the authoritative workflow.
import hashlib, json, os, re, secrets, shutil, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

AUTH_STEPS = [
    "Refuse malformed inputs and a run from another branch",
    "Check out the BASE only (plain git, no stored credentials)",
    "Read the pull request through the API and refuse anything but one added proof file",
    "Download that one file as data",
    "The posted statement for the gap, and the import rule",
    "Install the pinned Lean toolchain",
    "Fetch the prebuilt Mathlib and build the trusted parts",
    "Swap space for the verifier",
    "Put the file in place and lock the tree",
    "Run the BASE checker on the file (the only step that runs outside code)",
    "Print the checker's last line, MANIFEST, and the verdict",
]
PREPARE = [0, 1, 5, 6]
PER_FILE = [0, 2, 3, 4, 6, 7, 8, 9, 10]
NONCE = secrets.token_hex(8)
TAG = f"BATCH-{NONCE}"
EXPR = re.compile(r"\$\{\{\s*([^}]*?)\s*\}\}")


def say(*a):
    print(TAG, *a, flush=True)


def fault(msg):
    say("FAULT", msg)
    sys.exit(3)


def rm_root(path):
    # Root removal never goes through a shell (pnp red, 30 Nov): the path is one argv entry after --.
    subprocess.run(["sudo", "rm", "-rf", "--", path], check=True, capture_output=True)


def sh(cmd, check=True):
    return subprocess.run(cmd, shell=True, check=check, text=True, capture_output=True).stdout.strip()


def evaluate(value, ctx):
    # Only the expressions authoritative.yml's check job uses today; anything else stops the batch (fail closed).
    def one(m):
        key = m.group(1)
        if key not in ctx:
            fault(f"authoritative.yml uses an expression this driver does not know: {key}")
        return ctx[key]
    return EXPR.sub(one, str(value))


def run_step(i, k, step, env, rt, outs, ctx):
    gh_env, gh_out = os.path.join(rt, f"env.{k}"), os.path.join(rt, f"out.{k}")
    open(gh_env, "w").close(); open(gh_out, "w").close()
    e = dict(env)
    for name, v in (step.get("env") or {}).items():
        e[name] = evaluate(v, ctx)
    e.update(GITHUB_ENV=gh_env, GITHUB_OUTPUT=gh_out, RUNNER_TEMP=rt, GITHUB_STEP_SUMMARY=os.path.join(rt, "summary"))
    script = os.path.join(rt, f"step.{k}.sh")
    with open(script, "w") as f:
        f.write(step["run"])
    limit = 60 * int(step.get("timeout-minutes") or 360)
    say("STEP", i, k + 1, "BEGIN")
    t0 = time.monotonic()
    p = subprocess.Popen(["bash", "-e", script], env=e, cwd=os.environ.get("GITHUB_WORKSPACE", "/"), start_new_session=True)
    try:
        code = p.wait(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); p.wait(); code = -1
        say("STEP", i, k + 1, "TIMEOUT", limit)
    secs = round(time.monotonic() - t0, 1)
    say("STEP", i, k + 1, "END", code, secs)
    # GITHUB_ENV and GITHUB_OUTPUT, the plain NAME=value form only (all authoritative.yml writes).
    for path, into in ((gh_env, env), (gh_out, outs.setdefault(step.get("id") or f"#{k}", {}))):
        for line in open(path).read().splitlines():
            if not line:
                continue
            if "<<" in line.split("=", 1)[0] or "=" not in line:
                fault(f"step {k + 1} wrote a {os.path.basename(path)} line of a form this driver does not read")
            n, v = line.split("=", 1)
            into[n] = v
    return ("success" if code == 0 else "failure"), secs


def run_steps(i, idxs, steps, base_env, rt, ctx, after=None):
    # after(k), when given, runs once each step index k is done or skipped, before the next step starts.
    env, outs, outcome, failed, times = dict(base_env), {}, {}, False, {}
    for k in idxs:
        s = steps[k]
        cond = s.get("if")
        if cond not in (None, "always()"):
            fault(f"step {k + 1} has a condition this driver does not know: {cond}")
        if failed and cond != "always()":
            outcome[k] = "skipped"; say("STEP", i, k + 1, "SKIPPED")
        else:
            ctx["steps.run.outputs.code"] = outs.get("run", {}).get("code", "")
            ctx["steps.run.outcome"] = outcome.get(9, "skipped" if 9 in idxs else "")
            outcome[k], times[k + 1] = run_step(i, k, s, env, rt, outs, ctx)
            if outcome[k] != "success":
                failed = True
        if after:
            after(k)
    return env, outcome, times


def fresh_temp(root, name):
    d = os.path.join(root, name)
    os.makedirs(d, mode=0o700)
    return d


def base_roots(W):
    # THE SHARED BASE (seat-ogchecker-2, 30 Nov): what every file of the batch is judged on and that git status does not
    # see: the prepared lake tree (Mathlib, the definitions, checklemma) less the two output folders of the locked build,
    # the pinned Lean, and the node every file's checker copy is taken from.
    node = os.path.realpath(shutil.which("node") or "/nonexistent")
    excl = {f"{W}/base/lean/.lake/build/{d}/PEqualNP/Outside" for d in ("lib/lean", "ir")}
    return [f"{W}/base/lean/.lake", f"{W}/elan", node], excl


def base_list(W):
    # Every entry: path -> (type, size, link target, owner uid). Modes and times are left out on purpose: authoritative's
    # lock step runs chmod -R over the tree for every file (new ctime, same content), and lake may rewrite an unchanged trace.
    roots, excl = base_roots(W)
    out = {}
    def add(p):
        st = os.lstat(p)
        kind = "l" if os.path.islink(p) else "d" if os.path.isdir(p) else "f"
        out[p] = (kind, st.st_size if kind == "f" else 0, os.readlink(p) if kind == "l" else "", st.st_uid)
    for r in roots:
        if not os.path.lexists(r):
            out[r] = ("missing", 0, "", -1); continue
        add(r)
        for d, dirs, files in os.walk(r):
            dirs[:] = [x for x in dirs if os.path.join(d, x) not in excl]
            for x in dirs + files:
                add(os.path.join(d, x))
    return out


def content(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def contents(listing, paths=None):
    # sha256 of every file's content (of `paths` only, when given), in parallel (hashlib lets go of the GIL).
    files = sorted(p for p, v in listing.items() if v[0] == "f" and (paths is None or p in paths))
    with ThreadPoolExecutor(os.cpu_count() or 4) as ex:
        return dict(zip(files, ex.map(content, files)))


def base_hash(listing):
    # The listing plus the sha256 of every file's content.
    sums = contents(listing)
    h = hashlib.sha256()
    for p in sorted(listing):
        h.update(json.dumps([p, *listing[p], sums.get(p, "")]).encode() + b"\n")
    return h.hexdigest()


def base_after_step7(W, prepared):
    # Taken right after a file's step 7 (its own TRUSTED base build) and before the lock step and any outside code: the
    # entries that build added, with their contents. Only these may be removed after the file (seat-ogchecker-2, 30 Nov).
    listing = base_list(W)
    extra = set(listing) - set(prepared["list"])
    return {"list": listing, "extra": extra, "sums": contents(listing, extra)}


def base_restore(W, prepared, step7, uid):
    # 1. Against the step-7 listing: nothing new, nothing changed, nothing gone, outside the two output folders; the
    #    step-7 extras still hold the bytes the trusted build wrote. 2. No entry of the shared base belongs to the
    #    locked account's uid. 3. The step-7 extras are removed and the whole shared base must hash as after prepare.
    # Anything else is DIRTY: later files FAULT and every earlier result is TAINTED. Nothing unknown is ever deleted.
    t0 = time.monotonic()
    step7 = step7 or {"list": prepared["list"], "extra": set(), "sums": {}}
    now = base_list(W)
    secs = lambda: round(time.monotonic() - t0, 1)
    new = sorted(set(now) - set(step7["list"]))
    if new:
        return f"{len(new)} entries appeared in the shared base after the file's trusted base build", secs(), 0
    changed = [p for p in step7["list"] if now.get(p) != step7["list"][p]]
    if changed:
        return f"{len(changed)} entries of the shared base changed or went after the file's trusted base build", secs(), 0
    if uid and any(v[3] == int(uid) for v in now.values()):
        return f"an entry of the shared base belongs to the locked account (uid {uid})", secs(), 0
    if contents(now, step7["extra"]) != step7["sums"]:
        return "an entry the file's trusted base build wrote changed after it", secs(), 0
    extra = sorted(step7["extra"])
    for p in extra:
        if os.path.lexists(p) and not any(p.startswith(q + "/") for q in extra if q != p):
            rm_root(p)
    got = base_hash(base_list(W))
    if got != prepared["hash"]:
        return f"the shared base (prepared lake tree, Lean or node) differs from the prepared one ({got[:16]} vs {prepared['hash'][:16]})", secs(), len(extra)
    return None, secs(), len(extra)


def reset(W, base_env, i):
    # Put back what one file changed, as this account (and root where the authoritative steps used sudo).
    file = None
    pf = os.path.join(W, "in", "pr.file")
    if os.path.isfile(pf):
        file = open(pf).read().strip()
    uid = sh("id -u outsider 2>/dev/null || true")
    if uid and not uid.isdigit():
        return "the locked account's uid is not a number"
    sh("sudo /usr/bin/pkill -KILL -u outsider || true", check=False)
    time.sleep(1)
    if uid and sh(f"pgrep -u {uid} || true"):
        return f"a process of the locked account (uid {uid}) is still alive"
    for f in sh("swapon --show=NAME --noheadings").splitlines():
        if f.endswith("/pnp-swap"):
            subprocess.run(["sudo", "swapoff", "--", f], check=True, capture_output=True); rm_root(f)
    for d in ("in", "api", "aside", "queue", "head"):
        rm_root(f"{W}/{d}")
    for d in ("lib/lean", "ir"):
        rm_root(f"{W}/base/lean/.lake/build/{d}/PEqualNP/Outside")
    rm_root(f"{W}/base/lean/.lake/check.lock")
    if file and re.fullmatch(r"lean/PEqualNP/Outside/[A-Za-z0-9_]+\.lean", file):
        p = os.path.join(W, "base", file)
        if subprocess.run(["git", "-C", f"{W}/base", "ls-files", "--error-unmatch", file], capture_output=True).returncode == 0:
            sh(f"git -C '{W}/base' checkout -q -- '{file}'")
        else:
            rm_root(p)
    if uid:
        sh("sudo userdel -r outsider >/dev/null 2>&1 || sudo userdel outsider")
        # Hold the old uid, so the next file's `useradd --system outsider` cannot be given it again.
        sh(f"sudo useradd --system --no-create-home --shell /usr/sbin/nologin --uid {uid} pnp-held-{i}")
        left = sh(f"sudo find '{W}' /tmp /var/tmp /dev/shm /home -xdev -uid {uid} -print -quit 2>/dev/null || true")
        if left:
            return f"a file of the locked account (uid {uid}) was left behind"
    unit = f"pnp-check-{os.environ.get('GITHUB_RUN_ID', '')}.scope"
    if sh(f"systemctl is-active '{unit}' 2>/dev/null || true") == "active":
        return "the checker's scope of the last file is still active"
    if sh(f"git -C '{W}/base' status --porcelain --untracked-files=all -- . ':!lean/.lake'"):
        return "the base tree is not clean after the reset"
    return None


def main():
    if len(sys.argv) != 4:
        fault("usage: batch-judge.py <authoritative.json> <list.json> <token file>")
    auth = json.load(open(sys.argv[1]))
    entries = json.load(open(sys.argv[2]))
    token = open(sys.argv[3]).read().strip()
    os.unlink(sys.argv[3])
    job = auth["jobs"]["check"]
    steps = job["steps"]
    names = [s.get("name") for s in steps]
    if names != AUTH_STEPS:
        fault("authoritative.yml's check job steps are not the eleven this driver was reviewed against")
    for s in steps:
        if "run" not in s or "${{" in s["run"] or s.get("shell") or s.get("uses") or s.get("working-directory"):
            fault(f"step {s.get('name')!r} is not a plain run step without expressions")
    say("NONCE", NONCE, "files", len(entries))
    root = os.environ["RUNNER_TEMP"]
    batch_env = {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN")}

    def context(e):
        return {"inputs.pr": e["pr"], "inputs.gap": e["gap"], "inputs.kind": e.get("kind", ""),
                "inputs.cores": e.get("cores", ""), "inputs.open_claims": "", "inputs.read": e.get("read", ""),
                "inputs.pool": "", "github.event.repository.default_branch": os.environ["DEFAULT_BRANCH"],
                "github.token": token}

    def job_env(e, ctx):
        env = dict(batch_env)
        for n, v in (job.get("env") or {}).items():
            env[n] = evaluate(v, ctx)
        return env

    # PREPARE, once.
    t0 = time.monotonic()
    ctx = context(entries[0])
    rt = fresh_temp(root, "prepare")
    env = job_env(entries[0], ctx)
    W = env["W"]
    # Step 7 reads the listed base imports from in/base-imports.txt; the prepare build lists none.
    env_after, outcome, times = run_steps("P", PREPARE[:3], steps, env, rt, ctx)
    if any(v != "success" for v in outcome.values()):
        fault("the prepare steps failed; no file was judged")
    os.makedirs(f"{W}/in", exist_ok=True); open(f"{W}/in/base-imports.txt", "w").close()
    env_after, outcome2, times2 = run_steps("P", PREPARE[3:], steps, env_after, rt, ctx)
    if any(v != "success" for v in outcome2.values()):
        fault("the prepare build failed; no file was judged")
    carried = {k: v for k, v in env_after.items() if k == "TC_BIN"}
    for d in ("in", "api", "aside", "queue", "head"):
        rm_root(f"{W}/{d}")
    th = time.monotonic()
    listing = base_list(W)
    prepared = {"list": listing, "hash": base_hash(listing)}
    say("PREPARE", json.dumps({"seconds": round(time.monotonic() - t0, 1), "steps": {**times, **times2},
                               "base_hash": prepared["hash"], "base_entries": len(listing), "hash_seconds": round(time.monotonic() - th, 1)}))

    dirty = None
    for i, e in enumerate(entries, 1):
        if dirty:
            say("RESULT", json.dumps({"i": i, "pr": e["pr"], "gap": e["gap"], "verdict": f"VERDICT: FAULT (batch stopped: {dirty})", "seconds": 0}))
            continue
        t1 = time.monotonic()
        ctx = context(e)
        rt = fresh_temp(root, f"file{i}")
        env = job_env(e, ctx); env.update(carried)
        seen = {}
        def after(k):
            if k == 6:  # step 7 done (or skipped): the trusted base build is over, no outside code has run yet
                seen["step7"] = base_after_step7(W, prepared)
        _, outcome, times = run_steps(i, PER_FILE, steps, env, rt, ctx, after)
        verdict = ""
        sp = os.path.join(rt, "summary")
        if os.path.isfile(sp):
            v = [l for l in open(sp).read().splitlines() if l.startswith("VERDICT: ")]
            verdict = v[-1] if v else ""
        t2 = time.monotonic()
        uid = sh("id -u outsider 2>/dev/null || true")
        dirty = reset(W, batch_env, i)
        base_dirty, hash_secs, removed = base_restore(W, prepared, seen.get("step7"), uid)
        dirty = dirty or base_dirty
        shutil.rmtree(rt, ignore_errors=True)
        say("RESULT", json.dumps({"i": i, "pr": e["pr"], "gap": e["gap"], "verdict": verdict or "VERDICT: (none written)",
                                  "verdict_exit": outcome.get(10), "seconds": round(t2 - t1, 1),
                                  "reset_seconds": round(time.monotonic() - t2, 1), "hash_seconds": hash_secs,
                                  "base_entries_removed": removed, "steps": times}))
        if dirty:
            say("FAULT", f"after file {i}: {dirty}; every later file is a FAULT")
            if base_dirty:
                # The change may have come from any earlier file's run, so no result of this batch stands.
                say("TAINTED", json.dumps(list(range(1, i + 1))))
    say("DONE")
    sys.exit(3 if dirty else 0)


if __name__ == "__main__":
    main()
