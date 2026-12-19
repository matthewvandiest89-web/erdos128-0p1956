#!/usr/bin/env python3
"""Compile the bundle modules of manifest.tsv with plain `lean -o`, in dependency order.

Started by replay.sh, which sets LEAN_PATH (build dir : lake project) and performs the safety checks.

  * a module starts only when all its bundle dependencies are OK; among ready modules the slowest
    (measured time_s in manifest.tsv) starts first, strictly head of line;
  * at most --workers Lean processes; each runs in its own systemd user scope with
    MemoryMax=<cap>G and MemorySwapMax=0 (--scope 1).  cap = clamp(ceil(1.15*peak_gib + 0.5),
    --cap-min, --cap-max), peak_gib = peak measured in the original run (manifest column);
  * a module starts only if the caps of all running modules plus its own stay <= --budget
    (a module may always start alone) and MemAvailable >= max(--min-free, cap + 1);
  * <build>/<M>.log per module; <build>/<M>.ok = JSON {source, olean, deps} sha256s;
    a module whose .ok matches the current source, olean and dependency oleans is skipped (resume);
  * FAIL if exit code != 0, no olean, or the log contains `error:`, `declaration uses 'sorry'`
    or `sorryAx`; AXIOM if any `depends on axioms` line names an axiom outside
    {propext, Classical.choice, Quot.sound};
  * after the first failure no new module starts; running ones finish; exit code 1.
Files: <build>/progress, <build>/timing.tsv.
--simulate N : no compilation; prints the expected wall time with the measured times (planning).
"""
import argparse, hashlib, heapq, json, math, os, re, subprocess, sys, time
from pathlib import Path

AX_OK = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"error:|declaration uses 'sorry'|sorryAx")
AXLINE = re.compile(r"depends on axioms: \[([^\]]*)\]")


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def mem_available_gb():
    try:
        for line in open("/proc/meminfo"):
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / 1048576
    except OSError:
        pass
    return float("inf")


def load(pkg):
    mods, order = {}, []
    for line in (pkg / "manifest.tsv").read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        m, kind, path, h, deps, peak, tm, origin = line.split("\t")
        if kind != "bundle":
            continue
        mods[m] = dict(path=pkg / path, sha=h, deps=[d for d in deps.split(",") if d],
                       peak=float(peak) if peak else None, time=float(tm) if tm else 30.0)
        order.append(m)
    for m in mods.values():
        m["deps"] = [d for d in m["deps"] if d in mods]   # lake modules come from LEAN_PATH
    return mods, order


def cap_of(m, a):
    pk = m["peak"]
    if pk is None:
        return a.cap_min
    return int(min(a.cap_max, max(a.cap_min, math.ceil(1.15 * pk + 0.5))))


def simulate(mods, a):
    """event simulation of the scheduler with the measured times (no memory feedback)."""
    done, running, t, caps = set(), [], 0.0, {}
    pending = set(mods)
    while pending or running:
        ready = sorted((n for n in pending if all(d in done for d in mods[n]["deps"])),
                       key=lambda n: (-mods[n]["time"], n))
        started = False
        if ready and len(running) < a.workers:
            n = ready[0]
            c = cap_of(mods[n], a)
            if not running or sum(caps.values()) + c <= a.budget:
                heapq.heappush(running, (t + mods[n]["time"], n)); caps[n] = c; pending.discard(n)
                started = True
        if started:
            continue
        t, n = heapq.heappop(running); caps.pop(n); done.add(n)
    return t


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", default=str(Path(__file__).resolve().parent.parent))
    ap.add_argument("--build", default=None)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--budget", type=float, default=19.0)
    ap.add_argument("--cap-min", type=int, default=6)
    ap.add_argument("--cap-max", type=int, default=20)
    ap.add_argument("--min-free", type=float, default=8.0)
    ap.add_argument("--timeout", type=int, default=14400)
    ap.add_argument("--gap", type=float, default=5.0, help="seconds between two starts")
    ap.add_argument("--scope", type=int, default=1)
    ap.add_argument("--only", default="", help="space separated modules (plus their dependencies)")
    ap.add_argument("--simulate", action="store_true")
    a = ap.parse_args()
    pkg = Path(a.pkg).resolve()
    mods, order = load(pkg)
    if a.simulate:
        t = simulate(mods, a)
        print("modules %d, sum of measured times %.1f h, simulated wall time with %d workers: %.1f h"
              % (len(mods), sum(m["time"] for m in mods.values()) / 3600, a.workers, t / 3600))
        return
    out = Path(a.build).resolve() if a.build else pkg / "build"
    out.mkdir(parents=True, exist_ok=True)
    src = pkg / "src"
    want = set(mods)
    if a.only:
        want, todo = set(), a.only.split()
        while todo:
            n = todo.pop()
            if n not in mods:
                sys.exit("unknown module " + n)
            if n not in want:
                want.add(n); todo += mods[n]["deps"]
    for n in want:                                     # sources must be exactly the manifest ones
        if sha(mods[n]["path"]) != mods[n]["sha"]:
            sys.exit("source of %s does not match manifest.tsv" % n)
    prog = open(out / "progress", "a", encoding="utf-8")
    tim = out / "timing.tsv"
    if not tim.exists():
        tim.write_text("module\tstatus\twall_s\ttime_e_s\tmaxrss_kb\tcap_g\twhen\n")

    def say(msg):
        line = time.strftime("%Y-%m-%d %H:%M:%S ") + msg
        print(line, flush=True); prog.write(line + "\n"); prog.flush()

    def record(n):
        return {"source": mods[n]["sha"], "olean": sha(out / (n + ".olean")),
                "deps": {d: sha(out / (d + ".olean")) for d in mods[n]["deps"]}}

    state = {}
    for n in [x for x in order if x in want]:          # topological: deps are decided first
        ok, obj = out / (n + ".ok"), out / (n + ".olean")
        good = False
        if ok.exists() and obj.exists() and all(state.get(d) == "OK" for d in mods[n]["deps"]):
            try:
                good = json.loads(ok.read_text()) == record(n)
            except (ValueError, OSError):
                good = False
        state[n] = "OK" if good else "PENDING"
    say("PLAN modules=%d already_ok=%d workers=%d budget=%gG caps=%d..%dG min_free=%gG scope=%d"
        % (len(want), sum(s == "OK" for s in state.values()), a.workers, a.budget, a.cap_min, a.cap_max,
           a.min_free, a.scope))
    timebin = ["/usr/bin/time", "-f", "%e s %M KB"] if os.path.exists("/usr/bin/time") else []
    running, caps, failed, last_start, t_begin = {}, {}, False, 0.0, time.time()
    total = sum(mods[n]["time"] for n in want if state[n] != "OK")
    done_t = 0.0

    def launch(n):
        obj, log = out / (n + ".olean"), out / (n + ".log")
        for f in (obj, out / (n + ".ok"), out / (n + ".ilean")):
            if f.exists():
                f.unlink()
        cmd = ["nice", "-n", "15"]
        if a.scope:
            cmd += ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=%dG" % caps[n],
                    "-p", "MemorySwapMax=0"]
        cmd += ["timeout", "-k", "10", str(a.timeout)] + timebin + \
               [a.lean, "-j1", "-s262144", "-R", str(src), "-o", str(obj), str(mods[n]["path"])]
        fh = open(log, "wb")
        running[n] = (subprocess.Popen(cmd, stdout=fh, stderr=subprocess.STDOUT, cwd=str(pkg)), fh, time.time())
        say("START %s (running %d, cap %dG, MemAvailable %.1f GiB)" % (n, len(running), caps[n], mem_available_gb()))

    def finish(n, code, t0):
        nonlocal failed, done_t
        obj, log = out / (n + ".olean"), out / (n + ".log")
        text = log.read_text(encoding="utf-8", errors="replace")
        status = "OK"
        if code or not obj.exists() or obj.stat().st_size == 0 or BAD.search(text):
            status = "FAIL"
        for ax in AXLINE.findall(text):
            names = {x.strip() for x in ax.split(",") if x.strip()}
            if not names <= AX_OK:
                status = "AXIOM"
        if sha(mods[n]["path"]) != mods[n]["sha"]:
            status = "SOURCE-CHANGED"
        mm = re.findall(r"^([0-9.]+) s ([0-9]+) KB$", text, re.M)
        e, rss = mm[-1] if mm else ("", "")
        wall = time.time() - t0
        if status == "OK":
            (out / (n + ".ok")).write_text(json.dumps(record(n), sort_keys=True) + "\n")
        else:
            failed = True
            if obj.exists():
                obj.unlink()
        state[n] = status
        with open(tim, "a") as f:
            f.write("%s\t%s\t%.2f\t%s\t%s\t%d\t%s\n" % (n, status, wall, e, rss, caps.get(n, 0), time.strftime("%H:%M:%S")))
        done_t += mods[n]["time"]
        el = time.time() - t_begin
        eta = el * (total - done_t) / done_t if done_t > 0 else 0
        say("%s %s %.1fs %s KB (exit %d) | ok %d/%d, est. left %.1f h"
            % (status, n, wall, rss, code, sum(s == "OK" for s in state.values()), len(want), eta / 3600))
        if status != "OK":
            errs = [l for l in text.splitlines() if BAD.search(l) or "axioms" in l][:5]
            say("  see %s : %s" % (log, " | ".join(errs)[:500]))

    while True:
        for n, (p, fh, t0) in list(running.items()):
            code = p.poll()
            if code is not None:
                fh.close(); del running[n]
                finish(n, code, t0); caps.pop(n, None)
        ready = [n for n in want if state[n] == "PENDING" and n not in running
                 and all(state[d] == "OK" for d in mods[n]["deps"])]
        if not running and (failed or not ready):
            break
        if ready and not failed and len(running) < a.workers:
            ready.sort(key=lambda n: (-mods[n]["time"], n))
            n = ready[0]
            c = cap_of(mods[n], a)
            if (time.time() - last_start >= (a.gap if running else 0)
                    and (not running or sum(caps.values()) + c <= a.budget)
                    and mem_available_gb() >= max(a.min_free, c + 1 if running else 0)):
                caps[n] = c
                launch(n)
                last_start = time.time()
                continue
        time.sleep(1)
    pend = sorted(n for n in want if state[n] != "OK")
    say("EXIT %s: ok %d, not ok %d%s" % ("FAILED" if pend else "COMPLETE", len(want) - len(pend), len(pend),
                                           " (e.g. %s)" % ", ".join(pend[:5]) if pend else ""))
    sys.exit(1 if pend else 0)


if __name__ == "__main__":
    main()
