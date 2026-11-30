#!/usr/bin/env python3
# THE BATCH REPLAY (stage-3 spike, R-200 invariant 3: a batch verdict must reproduce the single-run verdict exactly).
# Read-only: it reads runs, jobs, logs and pull requests through `gh api`, and never starts, cancels or writes anything.
#   prepare <out.json> <pr[:run]>... [--scan 1000]
#       The spike set is CHOSEN BY ITS OWNER (seat-ogchecker-2), never by this tool. For each listed pull request it
#       reads the single authoritative run that judged it (the run id given after the colon, else the newest completed
#       run for that pull request among the last --scan runs), and writes the batch-judge list. It refuses, naming the
#       pull request, one that is not a proof or refutation run, has no verdict, is no longer open, or whose head moved
#       since its single run. Prints the dispatch command for the operator (this tool never dispatches).
#   compare <out.json> <batch run id> <pr:fresh run>...
#       Pairs each file's verdict step output in the batch run with a FRESH single authoritative run of the same pull
#       request that the operator dispatched beside the batch (the historical run is a third column only), line for
#       line after two masks (the base commit and the log timestamps). A row counts only when both runs completed with
#       a real verdict, on the same base commit, with the entry's inputs, naming the same pull request, gap and head,
#       with nonempty evidence, and not TAINTED (compare()); every other row is printed with its reasons and excluded.
#       The batch counts only when it finished cleanly (batch-judge workflow, run and job success, the driver's DONE
#       line); each side's verdict must carry its whole evidence (evidence(): ACCEPTED its last line, MANIFEST with
#       rests-on hashes, OUTSIDE record with file and statement hashes, base commit; REJECTED its last line; REFUSED its
#       quoted reason), never at a cut, else the row is excluded; a MATCH needs core and evidence equal.
# What it prints is ours: numbers, hashes, verdict lines and section names. No line of a pull request or of the checker's
# quoted output is printed (zero trust: outsider text is compared, never copied).
import hashlib, json, re, subprocess, sys

REPO = "open-goat/pequalnp-proofs"
TS = re.compile(r"^\d{4}-\d\d-\d\dT[\d:.]+Z ?")
NOISY = ("----- checker diagnostics", "----- the machine, last samples", "----- a build's output (tail)", "----- first errors of a build that failed")


def api(path, raw=False):
    out = subprocess.run(["gh", "api", path], check=True, capture_output=True, text=True).stdout
    return out if raw else json.loads(out)


def lines(log):
    return [TS.sub("", l) for l in log.splitlines()]


def env_of(ls):
    i = ls.index("env:")
    env = {}
    for l in ls[i + 1:]:
        if l.startswith("##[endgroup]"):
            break
        k, _, v = l.strip().partition(": ")
        env[k.rstrip(":")] = v
    return env


def single_verdict_block(ls):
    start = max(i for i, l in enumerate(ls) if l.startswith("##[group]Run # SECOND WALL"))
    i = ls.index("##[endgroup]", start) + 1
    out = []
    for l in ls[i:]:
        if l.startswith(("Evaluate and set job outputs", "Post job cleanup", "Cleaning up orphan processes", "##[group]")):
            break
        if not l.startswith("##["):
            out.append(l)
    return out


def batch_blocks(ls):
    first = next(l.split() for l in ls if re.match(r"BATCH-[0-9a-f]{16} NONCE ", l))
    nonce = first[2]
    # The verdict step's number, from the driver's first line (15 since stage 2; 11 before it printed one).
    vstep = first[first.index("verdict_step") + 1] if "verdict_step" in first else "11"
    tag = f"BATCH-{nonce}"
    blocks, results, prepare, cur, tainted, done = {}, {}, None, None, set(), False
    for l in ls:
        if l.startswith(tag + " "):
            p = l.split(" ", 2)
            rest = p[2] if len(p) > 2 else ""
            m = re.match(rf"STEP (\S+) {vstep} (BEGIN|END)", p[1] + " " + rest)
            if m and m.group(2) == "BEGIN":
                cur = blocks.setdefault(m.group(1), [])
            elif m:
                cur = None
            elif p[1] == "RESULT":
                r = json.loads(rest); results[r["pr"]] = r
            elif p[1] == "PREPARE":
                prepare = json.loads(rest)
            elif p[1] == "TAINTED":
                tainted |= {str(x) for x in json.loads(rest)}
            elif p[1] == "DONE":
                done = True
            continue
        if cur is not None and not l.startswith("##["):
            cur.append(l)
    return blocks, results, prepare, tainted, done


def mask(block):
    return [re.sub(r"^base commit: [0-9a-f]{40}", "base commit: <base>", l) for l in block]


def core(block):
    out, skip = [], False
    for l in block:
        if l.startswith("----- "):
            skip = l.startswith(NOISY)
        if not skip:
            out.append(l)
    return out


def sha(ls):
    return hashlib.sha256("\n".join(ls).encode()).hexdigest()[:16]


def check_job(run_id):
    jobs = api(f"repos/{REPO}/actions/runs/{run_id}/jobs")["jobs"]
    return next(j for j in jobs if j["name"] == "check"), jobs


def secs(j):
    from datetime import datetime
    t = lambda s: datetime.fromisoformat(s.replace("Z", "+00:00"))
    return round((t(j["completed_at"]) - t(j["started_at"])).total_seconds()) if j.get("completed_at") and j.get("started_at") else None


def single_of(run_id):
    job, jobs = check_job(run_id)
    ls = lines(api(f"repos/{REPO}/actions/jobs/{job['id']}/logs", raw=True))
    return job, jobs, ls, env_of(ls), single_verdict_block(ls)


def find_run(pr, scan):
    # The runs API does not carry the dispatch inputs, so a run is found by reading its log: give run ids when you have them.
    for page in range(1, scan // 100 + 1):
        for r in api(f"repos/{REPO}/actions/workflows/authoritative.yml/runs?status=completed&per_page=100&page={page}")["workflow_runs"]:
            try:
                got = single_of(r["id"])
            except (StopIteration, ValueError, subprocess.CalledProcessError, KeyError):
                continue
            if got[3].get("PR") == pr:
                return r["id"], got
    sys.exit(f"pr {pr}: no completed authoritative run for it among the last {scan}; give its run id as {pr}:<run>")


def prepare(out, specs, scan=1000):
    picked = []
    for spec in specs:
        pr, _, run = spec.partition(":")
        if not re.fullmatch(r"[1-9][0-9]{0,6}", pr) or (run and not run.isdigit()):
            sys.exit(f"{spec!r}: give a pull request number, optionally :<authoritative run id>")
        if run:
            job, jobs, ls, env, vb = single_of(run)
        else:
            run, (job, jobs, ls, env, vb) = find_run(pr, scan)
        r = api(f"repos/{REPO}/actions/runs/{run}")
        verdict = next((l for l in vb if l.startswith("VERDICT: ")), "")
        head = next((l.split()[2] for l in vb if l.startswith("head commit: ")), None)
        cur = api(f"repos/{REPO}/pulls/{pr}")
        why = ("its run judged pull request " + env.get("PR", "?") if env.get("PR") != pr else
               "its run is not a proof or refutation run" if env.get("KIND") not in ("", "check", "refute") or env.get("OPEN_CLAIMS") else
               "its run wrote no verdict" if not verdict else
               "it is no longer open" if cur["state"] != "open" else
               "its head moved since its single run" if (head and cur["head"]["sha"] != head) or (not head and cur["updated_at"] > r["created_at"]) else None)
        if why:
            sys.exit(f"pr {pr}: refused for the spike, {why}")
        read = next((l.split(": ", 1)[1] for l in ls if l.startswith("  READ: ")), "")
        picked.append({"entry": {"pr": pr, "gap": env["GAP"], "kind": env.get("KIND", ""), "cores": env.get("CORES", ""), "read": read},
                       "run": int(run), "job": job["id"], "base": r["head_sha"], "verdict": verdict, "head": head or cur["head"]["sha"],
                       "single_seconds": {"check": secs(job), "read": next((secs(j) for j in jobs if j["name"] == "read"), None)}})
        print(f"pr {pr}: run {run} {verdict}", file=sys.stderr)
    lst = [p["entry"] for p in picked]
    json.dump({"picked": picked, "list": lst}, open(out, "w"), indent=1)
    print(f"{len(picked)} prepared -> {out}")
    print("operator dispatch, ALL in one burst from main after the frozen diff is merged (compare counts a row only when its")
    print("fresh single run ran on the SAME base commit as the batch):")
    print(f"  gh workflow run batch-judge.yml -R {REPO} --ref main -f list='{json.dumps(lst, separators=(',', ':'))}'")
    for e in lst:
        print(f"  gh workflow run authoritative.yml -R {REPO} --ref main -f pr={e['pr']} -f gap={e['gap']} -f kind={e['kind']} -f cores={e['cores']} -f read=")
    print("read is left EMPTY on the fresh runs: no read job, so no receipt the intake could land on (the read input changes only")
    print("the job's record output, never a printed line, so the verdict block compared is the same).")
    print("NOTE: the fresh single runs are REAL authoritative runs: the intake must not take them as new verdicts (credit exactly")
    print("once); confirm the intake's handling of a second run of the same pull request and head before dispatch.")


def block_of(job_id):
    ls = lines(api(f"repos/{REPO}/actions/jobs/{job_id}/logs", raw=True))
    raw = single_verdict_block(ls)
    return ls, raw, mask(raw)


QUOTE_MAX = len("  | ") + 2000   # authoritative's quoted(): every quoted line is cut at 2000 characters
HEX64 = re.compile(r"[0-9a-f]{64}")


def sections(raw):
    out, cur = {}, None
    for l in raw:
        m = re.fullmatch(r"----- (.+) -----", l)
        if m:
            cur = out.setdefault(m.group(1), [])
        elif l.startswith("VERDICT: "):
            cur = None
        elif cur is not None:
            cur.append(l)
    return out


def evidence(raw):
    # The record a verdict rests on, from the verdict block as printed (og-validate, 30 Nov): (record, None) when
    # complete, (None, why) when a section is missing or may have been cut short. A cut line is never a match.
    v = real_verdict(verdict_of(raw))
    sec = sections(raw)
    quoted = [l for l in raw if l.startswith("  | ")]
    def one(name, prefix):
        got = [l for l in sec.get(name, []) if l.startswith("  | " + prefix)]
        return got[0] if len(got) == 1 else None
    if v == "ACCEPTED":
        last, man = one("last line", "ACCEPTED"), one("MANIFEST", "MANIFEST {")
        outside = [l for l in raw if l.startswith("OUTSIDE {")]
        base = [l.split()[2] for l in raw if l.startswith("base commit: ")]
        if not (last and man and len(outside) == 1 and len(base) == 1):
            return None, "missing evidence (last line, MANIFEST, OUTSIDE record or base commit)"
        # An ACCEPTED last line names every module the kernel re-checked and is at authoritative's 2000-character cut in
        # every accepted run measured (11 of 11, 30 Nov). That cut IS the record's canonical form: the receipt hashes exactly
        # it (authoritative.yml, lsha = ... cut -c1-2000), and the full module set with its hashes is in the MANIFEST,
        # which must be whole JSON below. So for ACCEPTED the cut last line is compared as printed, never excluded for it.
        try:
            mj, oj = json.loads(man[len("  | MANIFEST "):]), json.loads(outside[0][len("OUTSIDE "):])
        except ValueError:
            return None, "truncated evidence (MANIFEST or OUTSIDE record is not whole JSON)"
        rests = mj.get("rests_on")
        if not (isinstance(rests, list) and rests and all(HEX64.fullmatch(str(x.get("sha256", ""))) for x in rests)
                and HEX64.fullmatch(str(oj.get("file_sha256", ""))) and HEX64.fullmatch(str(oj.get("statement_sha256", "")))):
            return None, "missing evidence (file hash, statement hash or rests-on hashes)"
        # The check job prints no checker version of its own: the checker is the one at the base commit, so the base
        # commit stands for it (and must be the same commit on both sides).
        return {"verdict": v, "last": last, "manifest": mj, "file_sha256": oj["file_sha256"],
                "statement_sha256": oj["statement_sha256"], "checker_at": base[0], "outside": oj}, None
    if v == "REJECTED":
        last = one("last line", "REJECTED")
        if not last:
            return None, "missing evidence (the checker's REJECTED last line)"
        if len(last) >= QUOTE_MAX:
            return None, "truncated evidence (the checker's last line is at the cut)"
        return {"verdict": v, "reason": last}, None
    if v == "REFUSED":
        # A refusal before any build prints the guard's REFUSED lines quoted (at most 41 kept) and no sections.
        if sec or not quoted:
            return None, "missing evidence (the refusal's quoted reason)"
        if len(quoted) >= 41 or any(len(l) >= QUOTE_MAX for l in quoted):
            return None, "truncated evidence (the refusal's reason may be cut)"
        return {"verdict": v, "reason": quoted}, None
    return None, "no real verdict"


def verdict_of(block):
    return next((l for l in block if l.startswith("VERDICT: ")), "VERDICT: (none)")


def real_verdict(v):
    # A verdict on the proof: ACCEPTED, REJECTED or REFUSED. A FAULT, or no verdict line, says nothing about the proof.
    return v.split()[1] if re.match(r"VERDICT: (ACCEPTED|REJECTED|REFUSED) ", v) else None


def checked(block):
    # What the run itself says it judged: "pull request: N   gap: G ..." and "head commit: H ...".
    pr = next((re.match(r"pull request: (\d+)\s+gap: (\S+)", l) for l in block if l.startswith("pull request: ")), None)
    head = next((l.split()[2] for l in block if l.startswith("head commit: ")), None)
    return (pr.group(1), pr.group(2)) if pr else None, head


def compare(out, batch_run, fresh_specs):
    # Each batch result is paired with a FRESH single authoritative run of the same pull request, dispatched beside the
    # batch; the historical single run is a third column only. A row COUNTS only when ALL hold (og-validate, 30 Nov
    # 11:36Z), and every other row is printed with its reasons and excluded:
    #   both runs completed; a real verdict (not FAULT, not none) on each side; the SAME base commit; the fresh run's
    #   inputs (pr, gap, kind, cores) are the entry's; both runs name the same pull request and gap and the same head
    #   commit, which is the head the entry was prepared with; both verdict blocks nonempty with a nonempty core; the
    #   batch did not mark the row TAINTED.
    sel = json.load(open(out))
    fresh = dict(x.split(":", 1) for x in fresh_specs)
    brun = api(f"repos/{REPO}/actions/runs/{batch_run}")
    jobs = api(f"repos/{REPO}/actions/runs/{batch_run}/jobs")["jobs"]
    bj = next(j for j in jobs if j["name"] == "batch")
    blocks, results, prepare, tainted, done = batch_blocks(lines(api(f"repos/{REPO}/actions/jobs/{bj['id']}/logs", raw=True)))
    batch_base = brun["head_sha"]
    # THE BATCH COUNTS ONLY WHEN IT FINISHED CLEANLY: the batch-judge workflow, run and batch job concluded success, and
    # the driver's terminal DONE line in the log. Otherwise every row is excluded.
    clean = (brun.get("path") == ".github/workflows/batch-judge.yml" and brun.get("status") == "completed"
             and brun.get("conclusion") == "success" and bj.get("conclusion") == "success" and done)
    n = len(sel["picked"])
    counted = core_eq = strict_eq = 0
    print(f"batch run {batch_run} ({brun.get('status')}/{brun.get('conclusion')}, job {bj.get('conclusion')}, DONE {done}, counts {clean}) on {batch_base[:12]}: job {secs(bj)} s for {n} files; prepare {prepare and prepare['seconds']} s, "
          f"base hash {prepare and prepare.get('hash_seconds')} s over {prepare and prepare.get('base_entries')} entries")
    for p in sel["picked"]:
        e = p["entry"]; pr = e["pr"]; r = results.get(pr); why = []
        if not clean:
            why.append("batch not finished cleanly")
        if not r:
            print(f"pr {pr}: EXCLUDED (no result in the batch log)"); continue
        if pr not in fresh:
            print(f"pr {pr}: EXCLUDED (no fresh single run given)"); continue
        frun = api(f"repos/{REPO}/actions/runs/{fresh[pr]}")
        fjob, _ = check_job(fresh[pr])
        fls, fraw, single = block_of(fjob["id"])
        braw = blocks.get(str(r["i"]), [])
        batch = mask(braw)
        _, _, hist = block_of(p["job"])
        (bev, bwhy), (fev, fwhy) = evidence(braw), evidence(fraw)
        fenv = env_of(fls)
        bv, fv = verdict_of(batch), verdict_of(single)
        if frun["status"] != "completed" or frun["path"] != ".github/workflows/authoritative.yml":
            why.append("the fresh run is not a completed authoritative run")
        if not real_verdict(bv):
            why.append(f"the batch has no real verdict ({bv})")
        if not real_verdict(fv):
            why.append(f"the fresh run has no real verdict ({fv})")
        if r["verdict"] != bv:
            why.append("the batch's own result line and its verdict block disagree")
        if frun["head_sha"] != batch_base:
            why.append(f"different base commits ({frun['head_sha'][:12]} vs {batch_base[:12]})")
        if [fenv.get(k, "") for k in ("PR", "GAP", "KIND", "CORES")] != [e["pr"], e["gap"], e["kind"], e["cores"]] or fenv.get("OPEN_CLAIMS"):
            why.append("the fresh run's inputs are not the entry's")
        (bpg, bh), (fpg, fh) = checked(batch), checked(single)
        if not (bpg == fpg == (e["pr"], e["gap"])):
            why.append("the two runs do not both name this pull request and gap")
        if not (bh and bh == fh == p["head"]):
            why.append("the two runs do not both name the prepared head commit")
        if not batch or not single or not core(batch) or not core(single):
            why.append("empty evidence")
        if str(r["i"]) in tainted:
            why.append("TAINTED by the batch")
        if bwhy:
            why.append(f"batch side: {bwhy}")
        if fwhy:
            why.append(f"fresh side: {fwhy}")
        # A MATCH needs the cores AND the evidence records equal; a counted row that differs is a real disagreement.
        c, s = core(single) == core(batch) and bev == fev, single == batch and bev == fev
        counts = not why
        counted += counts; core_eq += counts and c; strict_eq += counts and s
        diff = sorted({l for l in single if l.startswith("----- ")} ^ {l for l in batch if l.startswith("----- ")})
        print(f"pr {pr}: {'COUNTED' if counts else 'EXCLUDED (' + '; '.join(why) + ')'}; batch {bv!r} fresh {fv!r} historical {verdict_of(hist)!r}; "
              f"evidence {'EQUAL' if bev == fev and bev else 'DIFFERS or incomplete'}; core+evidence {'EQUAL' if c else 'DIFFERS'} ({sha(core(single))} vs {sha(core(batch))}), strict {'EQUAL' if s else 'differs'}; "
              f"historical core vs batch {'EQUAL' if core(hist) == core(batch) else 'differs'}; "
              f"seconds batch {r['seconds']} (+reset {r.get('reset_seconds')}, of it hash {r.get('hash_seconds')}) fresh check {secs(fjob)} historical {p['single_seconds']}"
              + (f"; sections only on one side {diff}" if diff else ""))
    per = sorted(r["seconds"] + (r.get("reset_seconds") or 0) for r in results.values())
    print(f"COUNTED {counted}/{n}: CORE EQUAL {core_eq}/{counted}, STRICT EQUAL {strict_eq}/{counted}; tainted {len(tainted)}")
    if per:
        print(f"per-file seconds incl. reset: median {per[len(per) // 2]} min {per[0]} max {per[-1]}; "
              f"runner-seconds per file with prepare amortised: {round((sum(per) + (prepare['seconds'] if prepare else 0)) / len(per), 1)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if len(a) >= 3 and a[0] == "prepare":
        scan = int(a[a.index("--scan") + 1]) if "--scan" in a else 1000
        prepare(a[1], [x for i, x in enumerate(a[2:], 2) if x != "--scan" and a[i - 1] != "--scan"], scan)
    elif len(a) >= 4 and a[0] == "compare" and all(re.fullmatch(r"[1-9][0-9]*:[0-9]+", x) for x in a[3:]):
        compare(a[1], a[2], a[3:])
    else:
        sys.exit(__doc__ or "usage: batch-replay.py prepare <out.json> <pr[:run]>... | compare <out.json> <batch run id> <pr:fresh run>...")
