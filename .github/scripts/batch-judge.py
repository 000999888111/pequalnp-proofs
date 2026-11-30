#!/usr/bin/env python3
# BATCH JUDGE, the stage-3 SPIKE (R-199, R-200, 30 Nov). Runs ONLY in .github/workflows/batch-judge.yml, on a GitHub
# runner, never on a machine of ours. It judges N pull requests in one runner by running the CHECK JOB OF
# authoritative.yml ITSELF, step by step, once per file: the step texts are read from authoritative.yml at this base
# and run verbatim (bash -e, as Actions runs a step with no shell named), so a change to that file is a change here
# with no copy to drift. Only three things differ from N single runs:
#   1. The base is prepared ONCE, in two phases around the workflow's own restore of the prepared base (stage 2):
#      `pre` runs steps 1 (refuse inputs, for the first entry), 2 (check out the base) and 6 (the prepared base's key
#      and the root-owned references) and hands the key to batch-judge.yml, whose next step is authoritative's step 7
#      (actions/cache/restore, the same pin, key and folders: checked here); `main` then runs step 8 (verify, or set
#      aside) and steps 9 and 10 (cold) or 11 (on the verified prepared base) as their own `if:` conditions say, with
#      no listed base import. Each file then runs steps 1, 3, 4, 5, then 10 or 11 by the same condition (so its own
#      listed base imports are built exactly as in its single run), then 12, 13, 14, 15. "Step 7" below, the file's
#      TRUSTED base build, is that step 10 or 11.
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
#      batch the same way AND marks every result of the batch so far TAINTED. Nothing unknown is ever deleted. A dirty
#      result prints a DIRTY line: per stage (the trusted step 7, or after it) the count of entries new, gone, changed
#      and of other content, and up to 20 paths relative to the roots, plain names only and ONLY of entries the
#      prepared listing names (a new entry is counted, never named) (the step-7 snapshot
#      hashes every file's content for this; it is the diagnostic cost of the spike).
#   3. The verdict of each file is read from ITS OWN step summary file (written only by authoritative's verdict
#      step, in a folder of this account closed to every other one) and printed on one line of ours.
# Nothing from a pull request reaches this script but what the authoritative steps themselves read. The run
# credential reaches only the two steps that authoritative.yml gives it to (their env names GH_TOKEN).
# MODE: replay only. The batch's verdicts are compared with the single runs' (tools/batch-replay.py); nothing reads
# them as verdicts: the intake reads only the authoritative workflow.
import hashlib, json, os, re, secrets, shutil, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

AUTH_STEPS = [
    "Refuse malformed inputs and a run from another branch",                                   # 0
    "Check out the BASE only (plain git, no stored credentials)",                              # 1
    "Read the pull request through the API and refuse anything but one added proof file",      # 2
    "Download that one file as data",                                                          # 3
    "The posted statement for the gap, and the import rule",                                   # 4
    "The prepared base's key, and the folder as it is before the restore",                     # 5 id basekey
    "Restore the prepared base (restore only, the exact key)",                                 # 6 uses: (in batch-judge.yml)
    "Verify the prepared base, or set it aside for today's cold steps",                        # 7 id verify
    "Install the pinned Lean toolchain",                                                       # 8 if: cold
    "Fetch the prebuilt Mathlib and build the trusted parts",                                  # 9 if: cold
    "Build the trusted parts on the verified prepared base",                                   # 10 if: verified
    "Swap space for the verifier",                                                             # 11
    "Put the file in place and lock the tree",                                                 # 12
    "Run the BASE checker on the file (the only step that runs outside code)",                 # 13 id run
    "Print the checker's last line, MANIFEST, and the verdict",                                # 14 id verdict
]
RESTORE_STEP = 6
RESTORE_USES = "actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830"
RESTORE_PATHS = ["/opt/pnp/elan", "/opt/pnp/base/lean/.lake", "/opt/pnp/pnp-base.manifest"]
PRE = [0, 1, 5]
MAIN_PREP = [7, 8, 9, 10]
PER_FILE = [0, 2, 3, 4, 9, 10, 11, 12, 13, 14]
TRUSTED_BUILD_LAST = 10   # the file's trusted base build (step 10 or 11) is over once index 10 is done or skipped
RUN, VERDICT = 13, 14
COLD, WARM = "steps.verify.outputs.ok != 'yes'", "steps.verify.outputs.ok == 'yes'"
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


def run_steps(i, idxs, steps, base_env, rt, ctx, after=None, outs=None):
    # after(k), when given, runs once each step index k is done or skipped, before the next step starts. A step's
    # `if:` is one of the four authoritative uses; as in Actions, a condition without a status function also needs
    # every earlier step to have succeeded, and a false condition SKIPS the step (it is not a failure).
    env, outcome, failed, times = dict(base_env), {}, False, {}
    outs = {} if outs is None else outs
    for k in idxs:
        s = steps[k]
        cond = s.get("if")
        if cond not in (None, "always()", COLD, WARM):
            fault(f"step {k + 1} has a condition this driver does not know: {cond}")
        ok = outs.get("verify", {}).get("ok")
        if cond != "always()" and (failed or (cond == COLD and ok == "yes") or (cond == WARM and ok != "yes")):
            outcome[k] = "skipped"; say("STEP", i, k + 1, "SKIPPED")
        else:
            ctx["steps.run.outputs.code"] = outs.get("run", {}).get("code", "")
            ctx["steps.run.outcome"] = outcome.get(RUN, "skipped" if RUN in idxs else "")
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


def base_hash(listing, sums=None):
    # The listing plus the sha256 of every file's content.
    sums = contents(listing) if sums is None else sums
    h = hashlib.sha256()
    for p in sorted(listing):
        h.update(json.dumps([p, *listing[p], sums.get(p, "")]).encode() + b"\n")
    return h.hexdigest()


def base_diff(a_list, a_sums, b_list, b_sums, new_ok=False):
    # What differs from a to b, by kind: new, gone, changed (type, size, link target or owner), content (same entry, other bytes).
    d = {"new": [] if new_ok else sorted(set(b_list) - set(a_list)), "gone": sorted(set(a_list) - set(b_list)),
         "changed": sorted(p for p in a_list if p in b_list and a_list[p] != b_list[p])}
    d["content"] = sorted(p for p in a_list if p in b_list and a_list[p] == b_list[p] and a_sums.get(p) != b_sums.get(p))
    return d


SAFE_NAME = re.compile(r"[A-Za-z0-9_./+-]{1,300}")


def base_report(W, stage, d, prepared):
    # Counts by kind and up to 20 paths, relative to the prepared roots. A path is printed ONLY for an entry the PREPARED
    # listing already names (gone, changed, content): a new entry's name can be written by the outside file's own run,
    # so new entries are counted and never named (pnp red, 30 Nov). A named path is printed only if it is a plain name.
    roots, _ = base_roots(W)
    labels = list(zip(roots, ("lake", "elan", "node")))
    def rel(p):
        for r, lab in labels:
            if p == r or p.startswith(r + "/"):
                x = lab + p[len(r):]
                return x if SAFE_NAME.fullmatch(x) else "<odd name>"
        return "<odd name>"
    paths = [f"{k}:{rel(p)}" for k in ("gone", "changed", "content") for p in d[k] if p in prepared["list"]][:20]
    return {"stage": stage, **{k: len(d[k]) for k in ("new", "gone", "changed", "content")}, "paths": paths}


def base_after_step7(W, prepared):
    # Taken right after a file's step 7 (its own TRUSTED base build) and before the lock step and any outside code: the
    # whole shared base with every file's content hash (the diagnostic snapshot, seat-ogchecker-2 after spike 1). The
    # entries that build added are its extras, the only entries ever removed after the file; what it did to PREPARED
    # entries is kept apart, so a dirty result says whether the change came from the trusted step 7 or after it.
    t0 = time.monotonic()
    listing = base_list(W)
    sums = contents(listing)
    return {"list": listing, "sums": sums, "extra": set(listing) - set(prepared["list"]),
            "diff7": base_diff(prepared["list"], prepared["sums"], listing, sums, new_ok=True),
            "seconds": round(time.monotonic() - t0, 1)}


def base_restore(W, prepared, step7, uid):
    # 1. Against the step-7 snapshot: nothing new, gone, changed or of other content (lock or checker step). 2. The
    #    trusted step 7 itself changed no PREPARED entry (it may only add). 3. No entry belongs to the locked uid.
    # 4. The step-7 extras are removed and the whole shared base must hash as after prepare.
    # Anything else is DIRTY (later files FAULT, every earlier result TAINTED) and comes back with a report of which
    # entries differ and at which stage. Nothing unknown is ever deleted.
    t0 = time.monotonic()
    step7 = step7 or {"list": prepared["list"], "sums": prepared["sums"], "extra": set(),
                      "diff7": {"new": [], "gone": [], "changed": [], "content": []}}
    now = base_list(W)
    now_sums = contents(now)
    secs = lambda: round(time.monotonic() - t0, 1)
    after = base_diff(step7["list"], step7["sums"], now, now_sums)
    reports = []
    if any(step7["diff7"].values()):
        reports.append(base_report(W, "in the file's trusted step 7", step7["diff7"], prepared))
    if any(after.values()):
        reports.append(base_report(W, "after step 7 (lock or checker step)", after, prepared))
    if uid and any(v[3] == int(uid) for v in now.values()):
        reports.append({"stage": "owner", "locked_uid_entries": sum(v[3] == int(uid) for v in now.values())})
    if reports:
        return "the shared base changed: " + "; ".join(r["stage"] for r in reports), secs(), 0, reports
    extra = sorted(step7["extra"])
    for p in extra:
        if os.path.lexists(p) and not any(p.startswith(q + "/") for q in extra if q != p):
            rm_root(p)
    # A FRESH read of every byte after the cleanup (og-validate, 30 Nov): the final hash and its difference report
    # certify the base as it is now, never digests taken before the removal.
    final = base_list(W)
    final_sums = contents(final)
    got = base_hash(final, final_sums)
    if got != prepared["hash"]:
        d = base_diff(prepared["list"], prepared["sums"], final, final_sums)
        return (f"the shared base differs from the prepared one ({got[:16]} vs {prepared['hash'][:16]})", secs(), len(extra),
                [base_report(W, "after removing the step-7 extras", d, prepared)])
    return None, secs(), len(extra), None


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
    # Two phases (stage 2): `pre <authoritative.json> <list.json> <state.json>` runs steps 1, 2 and 6 and writes the
    # key to this workflow step's own output for batch-judge.yml's restore step; `main <authoritative.json> <list.json>
    # <state.json> <token file>` runs the rest, with RESTORE_HIT set by batch-judge.yml from that restore step.
    global NONCE, TAG
    if len(sys.argv) < 5 or sys.argv[1] not in ("pre", "main") or len(sys.argv) != (5 if sys.argv[1] == "pre" else 6):
        fault("usage: batch-judge.py pre <authoritative.json> <list.json> <state.json> | main <authoritative.json> <list.json> <state.json> <token file>")
    phase, auth, entries, state_path = sys.argv[1], json.load(open(sys.argv[2])), json.load(open(sys.argv[3])), sys.argv[4]
    token = ""
    if phase == "main":
        token = open(sys.argv[5]).read().strip()
        os.unlink(sys.argv[5])
    job = auth["jobs"]["check"]
    steps = job["steps"]
    names = [s.get("name") for s in steps]
    if names != AUTH_STEPS:
        fault("authoritative.yml's check job steps are not the fifteen this driver was reviewed against")
    for k, s in enumerate(steps):
        if k == RESTORE_STEP:
            w = s.get("with") or {}
            if not (s.get("uses") == RESTORE_USES and s.get("id") == "restore" and s.get("continue-on-error") is True
                    and set(w) == {"key", "path"} and w.get("key") == "${{ steps.basekey.outputs.key }}"
                    and str(w.get("path", "")).split() == RESTORE_PATHS and "run" not in s and not s.get("if")):
                fault("authoritative.yml's restore step is not the pinned restore of the three folders batch-judge.yml repeats")
        elif "run" not in s or "${{" in s["run"] or s.get("shell") or s.get("uses") or s.get("working-directory"):
            fault(f"step {s.get('name')!r} is not a plain run step without expressions")
    if [s.get("id") for s in steps][5:8] != ["basekey", "restore", "verify"] or steps[RUN].get("id") != "run" or steps[VERDICT].get("id") != "verdict":
        fault("authoritative.yml's step ids are not the ones this driver reads")
    if [s.get("if") for s in steps] != [None] * 8 + [COLD, COLD, WARM] + [None] * 3 + ["always()"]:
        fault("authoritative.yml's step conditions are not the ones this driver was reviewed against")
    root = os.environ["RUNNER_TEMP"]
    batch_env = {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN", "RESTORE_HIT")}

    def context(e, outs):
        return {"inputs.pr": e["pr"], "inputs.gap": e["gap"], "inputs.kind": e.get("kind", ""),
                "inputs.cores": e.get("cores", ""), "inputs.open_claims": "", "inputs.read": e.get("read", ""),
                "inputs.pool": "", "github.event.repository.default_branch": os.environ["DEFAULT_BRANCH"],
                "github.token": token, "steps.basekey.outputs.key": outs.get("basekey", {}).get("key", ""),
                "steps.restore.outputs.cache-hit": os.environ.get("RESTORE_HIT", "")}

    def job_env(e, ctx):
        env = dict(batch_env)
        for n, v in (job.get("env") or {}).items():
            env[n] = evaluate(v, ctx)
        return env

    if phase == "pre":
        say("NONCE", NONCE, "files", len(entries), "verdict_step", VERDICT + 1)
        t0 = time.monotonic(); outs = {}
        rt = fresh_temp(root, "prepare")
        env = job_env(entries[0], context(entries[0], outs))
        env_after, outcome, times = run_steps("P", PRE, steps, env, rt, context(entries[0], outs), outs=outs)
        key = outs.get("basekey", {}).get("key", "")
        if any(v != "success" for v in outcome.values()) or not re.fullmatch(r"pnp-base-v1-[0-9a-f]{64}", key):
            fault("the prepare steps (1, 2, 6) failed; no file was judged")
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"key={key}\n")
        with open(state_path, "w") as f:
            json.dump({"nonce": NONCE, "env": env_after, "outs": outs, "rt": rt, "times": times, "seconds": round(time.monotonic() - t0, 1)}, f)
        say("PRE", json.dumps({"seconds": round(time.monotonic() - t0, 1), "steps": times}))
        return

    state = json.load(open(state_path))
    NONCE = state["nonce"]; TAG = f"BATCH-{NONCE}"
    t0 = time.monotonic(); outs = state["outs"]; rt = state["rt"]
    ctx = context(entries[0], outs)
    W = state["env"]["W"]
    # The prepare build (step 10 or 11) reads the listed base imports from in/base-imports.txt; it lists none.
    os.makedirs(f"{W}/in", exist_ok=True); open(f"{W}/in/base-imports.txt", "w").close()
    env_after, outcome2, times2 = run_steps("P", MAIN_PREP, steps, state["env"], rt, ctx, outs=outs)
    if any(v == "failure" for v in outcome2.values()) or outs.get("verify", {}).get("ok") not in ("yes", "no"):
        fault("the prepare build (steps 8 to 11) failed; no file was judged")
    carried = {k: v for k, v in env_after.items() if k == "TC_BIN"}
    verified = outs["verify"]["ok"]
    for d in ("in", "api", "aside", "queue", "head"):
        rm_root(f"{W}/{d}")
    th = time.monotonic()
    listing = base_list(W)
    prepared = {"list": listing, "sums": contents(listing)}
    prepared["hash"] = base_hash(listing, prepared["sums"])
    say("PREPARE", json.dumps({"seconds": round(state["seconds"] + time.monotonic() - t0, 1), "prepared_base_used": verified,
                               "steps": {**state["times"], **times2}, "base_hash": prepared["hash"],
                               "base_entries": len(listing), "hash_seconds": round(time.monotonic() - th, 1)}))

    dirty = None
    for i, e in enumerate(entries, 1):
        if dirty:
            say("RESULT", json.dumps({"i": i, "pr": e["pr"], "gap": e["gap"], "verdict": f"VERDICT: FAULT (batch stopped: {dirty})", "seconds": 0}))
            continue
        t1 = time.monotonic()
        file_outs = {"verify": dict(outs["verify"])}   # the prepare's verify decides step 10 or 11, as in a single run
        ctx = context(e, outs)
        rt = fresh_temp(root, f"file{i}")
        env = job_env(e, ctx); env.update(carried)
        seen = {}
        def after(k):
            if k == TRUSTED_BUILD_LAST:  # the trusted base build (10 or 11) is over, no outside code has run yet
                seen["step7"] = base_after_step7(W, prepared)
        _, outcome, times = run_steps(i, PER_FILE, steps, env, rt, ctx, after, outs=file_outs)
        verdict = ""
        sp = os.path.join(rt, "summary")
        if os.path.isfile(sp):
            v = [l for l in open(sp).read().splitlines() if l.startswith("VERDICT: ")]
            verdict = v[-1] if v else ""
        t2 = time.monotonic()
        uid = sh("id -u outsider 2>/dev/null || true")
        dirty = reset(W, batch_env, i)
        base_dirty, hash_secs, removed, diag = base_restore(W, prepared, seen.get("step7"), uid)
        if diag:
            say("DIRTY", json.dumps({"i": i, "reports": diag}))
        dirty = dirty or base_dirty
        shutil.rmtree(rt, ignore_errors=True)
        say("RESULT", json.dumps({"i": i, "pr": e["pr"], "gap": e["gap"], "verdict": verdict or "VERDICT: (none written)",
                                  "verdict_exit": outcome.get(VERDICT), "seconds": round(t2 - t1, 1),
                                  "reset_seconds": round(time.monotonic() - t2, 1), "hash_seconds": hash_secs,
                                  "step7_snapshot_seconds": seen.get("step7", {}).get("seconds"),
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
