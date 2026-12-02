#!/usr/bin/env python3
"""selfcheck_changed.py STATE_FILE [--all] [--plan] [--shard I/K]

Judges the answers of this repository as tools/selfcheck.py does, with Lean's own judge inside the sandbox, with
one difference: an answer that was accepted before is not judged again while nothing it could depend on has
changed. On a goal with many answers the full check takes hours, and every accepted answer is a new commit.

What "nothing it could depend on" means. Each answer gets a key, a SHA-256 over:

  * the base: the toolchain, the lake files, the three tools that take part in judging (build.sh,
    make_challenges.py and this script) and every Lean file of the libraries that statements rest on, which are
    the libraries the lake file names other than Problems, Proofs and Cuts;
  * the job: its challenge file, its theorem names and the axioms it may use;
  * the answer file itself, and every file under Proofs/ that it imports, directly or through another.

Not in a key, because none of it can change a verdict: a manifest's note, a README, another problem's challenge,
another answer, a tool that does not judge (the daily comparison with the sources, say), a workflow file. What a
manifest says that does matter, the challenge's name, the theorem's names and the axioms, is in the job.

An answer is carried over only when a key equal to its present key is in STATE_FILE, and a key is written there
only after the judge accepted that answer in a run of this script. Change one byte of an answer, of a statement,
of a tool or of a pin, and the key is another: the answer is judged again. STATE_FILE is kept between runs by the
workflow's cache. A run with --all judges everything whatever the file says, and the workflow does that weekly.

One case more, for a goal that takes in new statements: THE STATEMENTS ONLY GREW. If the one thing that changed for an
answer is that Lean files of the statement libraries got longer at their ends, or that there are new ones, then every
statement the answer could rest on is, byte for byte, where it was. Such an answer is not judged again. It is BUILT
again, inside the sandbox, with the statements as they are now: if text added below broke it (a name it also declares,
say), the build fails and so does this check. What a build does not repeat is the judge's own comparison, its look at the axioms
and the five other kernels, which looked at the same statement and the same answer before. So a goal that takes in
another's text must still read that text for axioms and for words that change how a later proof is found. The weekly run with --all repeats those
too. For this the file keeps, for each answer, a hash of everything in its key but the statement libraries, and the
length and SHA-256 of each of their files as they were. "Longer at the end" is checked on the bytes: the old length's
worth of the present file must have the old hash. An import added at the top of a file changes its first bytes, so a
statements file that imports something new is not such a case, and everything is judged.

--plan judges nothing: it prints, for each answer, its key and whether it would be judged, built or carried over.

--shard I/K takes only the answers whose label falls into part I of K (by a hash of the label, so that an answer
stays in its part when others are added). A workflow runs the K parts as K jobs side by side, each with a state
file of its own, and a full pass over a goal with many heavy answers takes a K-th of the time.

An answer counts as accepted only when the judge exits with 0 AND prints its closing line, as in selfcheck.py.
No answers at all is a failure of this check, not a pass. Needs Python 3.11, git, and what tools/build.sh needs."""
import hashlib, json, os, re, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
argv = sys.argv[1:]
SHARD = None
if "--shard" in argv:
    at = argv.index("--shard"); m = re.fullmatch(r"(\d+)/(\d+)", argv[at + 1] if at + 1 < len(argv) else "")
    if not m or not int(m.group(1)) < int(m.group(2)): sys.exit("--shard takes I/K with I below K")
    SHARD = (int(m.group(1)), int(m.group(2))); del argv[at:at + 2]
args = [x for x in argv if not x.startswith("--")]
ALL, PLAN = "--all" in argv, "--plan" in argv
if len(args) != 1 or [x for x in argv if x.startswith("--") and x not in ("--all", "--plan")]:
    sys.exit("usage: selfcheck_changed.py STATE_FILE [--all] [--plan] [--shard I/K]")
STATE = args[0]


def sha(data): return hashlib.sha256(data).hexdigest()


def tracked():
    out = subprocess.run(["git", "ls-files", "-z"], capture_output=True, check=True).stdout.decode("utf-8")
    return sorted(p for p in out.split("\0") if p)


JUDGING_TOOLS = ("tools/build.sh", "tools/make_challenges.py", "tools/selfcheck_changed.py")
NOT_STATEMENTS = ("Problems", "Proofs", "Cuts")


def base_files():
    """What every verdict rests on: the toolchain, the lake files, the tools that judge, and the Lean files of the
    libraries that statements are written in. Read from the lake file, so that a directory of Lean files which is no
    library of the goal (reference proofs, pilots) is not counted, and a new library is."""
    import tomllib
    libs = [l["name"] for l in tomllib.load(open("lakefile.toml", "rb")).get("lean_lib", [])]
    assert libs and set(NOT_STATEMENTS) & set(libs), "lakefile.toml does not name the libraries this script expects"
    stem = [l for l in libs if l not in NOT_STATEMENTS]
    keep = []
    for p in tracked():
        if p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json") or p in JUDGING_TOOLS: keep.append(p)
        elif p.endswith(".lean") and any(p == l + ".lean" or p.startswith(l + "/") for l in stem): keep.append(p)
    for needed in ("lean-toolchain", "lakefile.toml", "tools/build.sh", "tools/make_challenges.py"):
        assert needed in keep, "the repository has no " + needed
    return keep


def base_key():
    h = hashlib.sha256()
    for p in base_files():
        h.update(p.encode("utf-8") + b"\0" + sha(open(p, "rb").read()).encode("ascii") + b"\n")
    return h.hexdigest()


def statement_files():
    """The Lean files of the statement libraries: the part of the base that may grow without a new judgement."""
    return [p for p in base_files() if p.endswith(".lean")]


def rest_key(j):
    """A hash of everything in an answer's key except the statement libraries' Lean files."""
    h = hashlib.sha256()
    for p in base_files():
        if not p.endswith(".lean"): h.update(p.encode("utf-8") + b"\0" + sha(open(p, "rb").read()).encode("ascii") + b"\n")
    h.update(json.dumps({k: j[k] for k in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms")}, sort_keys=True).encode("utf-8") + b"\n")
    files = sorted(closure(module_file(j["solution_module"]))); challenge = module_file(j["challenge_module"])
    if not files or not os.path.isfile(challenge): return None
    for p in [challenge] + files: h.update(p.encode("utf-8") + b"\0" + sha(open(p, "rb").read()).encode("ascii") + b"\n")
    return h.hexdigest()


def only_grew(old):
    """Every statement file that was there then is there now and begins with the bytes it had then."""
    if not isinstance(old, dict) or not old: return False
    for p, was in old.items():
        if not (isinstance(was, list) and len(was) == 2 and isinstance(was[0], int) and isinstance(was[1], str)) or not os.path.isfile(p): return False
        data = open(p, "rb").read()
        if len(data) < was[0] or sha(data[:was[0]]) != was[1]: return False
    return True


def module_file(module): return module.replace(".", "/") + ".lean"


def closure(path, seen=None):
    """The answer file and every file under Proofs/ it imports, directly or through another."""
    seen = set() if seen is None else seen
    if path in seen or not os.path.isfile(path): return seen
    seen.add(path)
    for m in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(Proofs\.[A-Za-z0-9_.']+)", open(path, encoding="utf-8", errors="replace").read(), flags=re.M):
        closure(module_file(m.group(1)), seen)
    return seen


def job_key(base, j):
    h = hashlib.sha256()
    h.update(base.encode("ascii") + b"\n")
    h.update(json.dumps({k: j[k] for k in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms")}, sort_keys=True).encode("utf-8") + b"\n")
    files = sorted(closure(module_file(j["solution_module"])))
    if not files: return None                      # the answer file is missing: never carried over
    challenge = module_file(j["challenge_module"])
    if not os.path.isfile(challenge): return None  # so is one without its challenge
    files = [challenge] + files
    for p in files: h.update(p.encode("utf-8") + b"\0" + sha(open(p, "rb").read()).encode("ascii") + b"\n")
    return h.hexdigest()


TOOL = [sys.executable, os.path.join("tools", "make_challenges.py")]
for step in (["--check"], ["--jobs", "judge_jobs.json"]):
    if subprocess.run(TOOL + step).returncode != 0: sys.exit("make_challenges.py %s failed" % step[0])
jobs = json.load(open("judge_jobs.json", encoding="utf-8"))
if not jobs: sys.exit("no answers to judge: that is a failure of this check, not a pass")
if SHARD:
    total = len(jobs)
    jobs = [j for j in jobs if int(sha(j["label"].encode("utf-8"))[:12], 16) % SHARD[1] == SHARD[0]]
    print("part %d of %d: %d of the goal's %d answers" % (SHARD[0], SHARD[1], len(jobs), total), flush=True)

state = {"accepted": {}}
if os.path.exists(STATE):
    try:
        loaded = json.load(open(STATE, encoding="utf-8"))
        if isinstance(loaded, dict) and isinstance(loaded.get("accepted"), dict): state = loaded
        else: print("the state file is not in the expected form: everything is judged")
    except Exception as e:
        print("the state file could not be read (%s): everything is judged" % e)
else:
    print("no state file: everything is judged")

base = base_key()
if not isinstance(state.get("grown"), dict): state["grown"] = {}
now = {p: [os.path.getsize(p), sha(open(p, "rb").read())] for p in statement_files()}
bad = judged = carried = built = 0


def remember(j, rk):
    """Note, for the case that the statements grow: what this answer's key held besides them, and what they were."""
    if rk is not None and state["grown"].get(j["label"]) != {"rest": rk, "stmt": now}:
        state["grown"][j["label"]] = {"rest": rk, "stmt": now}
        with open(STATE, "w", encoding="utf-8") as f: json.dump(state, f, indent=1)


for j in jobs:
    key = job_key(base, j); rk = rest_key(j)
    known = (not ALL) and key is not None and key in state["accepted"]
    was = state["grown"].get(j["label"]) if not ALL else None
    grew = (not known) and key is not None and rk is not None and isinstance(was, dict) and was.get("rest") == rk and only_grew(was.get("stmt"))
    if PLAN:
        print("%-12s %-42s %s" % ("carried over" if known else "to build" if grew else "to judge", j["label"], key)); carried += known; built += grew; judged += not known and not grew
        continue
    if known:
        print("%-8s %-42s        judged before; nothing it depends on has changed" % ("accepted", j["label"]), flush=True); carried += 1; remember(j, rk)
        continue
    if grew:
        t0 = time.time()
        r = subprocess.run(["bash", os.path.join("tools", "build.sh"), j["solution_module"]], capture_output=True, text=True)
        ok = r.returncode == 0; out = r.stdout + r.stderr
        lines = [l for l in out.split("\n") if l.strip()]; tell = next((l for l in lines if l.startswith("error:") or "bwrap" in l), lines[-1] if lines else "")
        print("%-8s %-42s %3.0fs  %s" % ("accepted" if ok else "REFUSED", j["label"], time.time() - t0,
              "built again, not judged again: the statements only grew at their ends" if ok else "it no longer builds with the statements as they are: exit %d: %s" % (r.returncode, tell[:120])), flush=True)
        built += 1; bad += not ok
        if ok:
            state["accepted"][key] = {"label": j["label"], "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "how": "built again after the statements grew"}
            with open(STATE, "w", encoding="utf-8") as f: json.dump(state, f, indent=1)
            remember(j, rk)
        continue
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
        json.dump({k: j[k] for k in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms")}, f); cfg = f.name
    t0 = time.time()
    r = subprocess.run(["bash", os.path.join("tools", "build.sh"), "--judge", cfg], capture_output=True, text=True)
    os.unlink(cfg)
    out = r.stdout + r.stderr
    ok = r.returncode == 0 and "Your solution is okay!" in out
    lines = [l for l in out.split("\n") if l.strip() and not l.startswith("Exporting")]
    tell = next((l for l in lines if l.startswith("error:") or "bwrap" in l), lines[-1] if lines else "")
    print("%-8s %-42s %3.0fs  %s" % ("accepted" if ok else "REFUSED", j["label"], time.time() - t0, "" if ok else "exit %d: %s" % (r.returncode, tell[:120])), flush=True)
    judged += 1; bad += not ok
    if ok and key is not None:
        state["accepted"][key] = {"label": j["label"], "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
        with open(STATE, "w", encoding="utf-8") as f: json.dump(state, f, indent=1)     # after every answer: a run that is stopped keeps what it did
        remember(j, rk)
if PLAN:
    print("%d answers: %d to judge, %d to build, %d carried over" % (len(jobs), judged, built, carried)); sys.exit(0)
print("%d of %d answers accepted: %d judged now, %d built again because the statements only grew, %d carried over from earlier runs" % (len(jobs) - bad, len(jobs), judged, built, carried))
sys.exit(1 if bad else 0)
