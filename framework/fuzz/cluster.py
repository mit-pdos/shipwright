#!/usr/bin/env python3

import argparse
import os
import random
import resource
import re
import shutil
import signal
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EXE = os.path.join(ROOT, ".lake/build/bin/fuzznode")
KEYGEN = os.path.join(ROOT, ".lake/build/bin/keygen")
OUT = os.environ.get("CLUSTER_OUT", os.path.join(HERE, "out"))

def no_core():
    if not os.environ.get("CLUSTER_CORE"):
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def mono_ms():
    return int(time.clock_gettime(time.CLOCK_MONOTONIC) * 1000)

def have_sskill():
    try:
        r = subprocess.run(["sudo", "-n", "true"], capture_output=True, timeout=5)
        return r.returncode == 0 and shutil.which("ss") is not None
    except Exception:
        return False

SSKILL = None

class Config:

    def __init__(self, seed, args):
        r = random.Random(seed)
        self.seed = seed
        self.n = r.randint(3, 5)
        self.length = r.randint(args.min_len, args.max_len)
        self.port = 24000 + (seed % 45) * 20
        self.pools = [r.choice([0, 0, 1, 2, 3]) for _ in range(self.n)]
        self.ahead = [r.choice(["true", "true", "false"]) for _ in range(self.n)]
        self.small_ahead = [r.random() < 0.3 for _ in range(self.n)]
        self.ahead_lim = [(r.randint(1, 8), r.randint(1, 16), r.randint(20, 500))
                          for _ in range(self.n)]
        self.big = r.choice([0, 1500, 4000, 8000])
        self.gap = r.choice([1, 2, 4, 8])
        self.maxbody = r.choice([200000, 200000, 1000000, 2000000])
        self.byz = r.choice(["none", "none", "nokeys", "keys", "keys"])
        self.mode = r.choice(["clean", "faults", "faults", "faults", "faults"])
        if args.mode:
            self.mode = args.mode
        if args.byz:
            self.byz = args.byz
        if args.pool is not None:
            self.pools = [args.pool] * self.n
        self.frng = random.Random(seed * 7919 + 1)
        pr = random.Random(seed * 104729 + 3)
        self.persist = [pr.choice([0, 1]) for _ in range(self.n)]
        if args.persist is not None:
            self.persist = [args.persist] * self.n

    def describe(self):
        pa = ",".join(str(p) for p in self.pools)
        pe = ",".join(str(p) for p in self.persist)
        return (f"N={self.n} len={self.length}s pools={pa} big={self.big} "
                f"gap={self.gap} maxbody={self.maxbody} byz={self.byz} "
                f"mode={self.mode} persist={pe}")

class Run:
    def __init__(self, cfg, dirname):
        self.cfg = cfg
        self.dir = dirname
        self.keys = os.path.join(dirname, "keys")
        self.control = os.path.join(dirname, "control")
        self.procs = {}
        self.inc = {}
        self.events = []
        self.killed = set()
        self.stopped = {}
        self.dead = set()
        self.restarting = set()
        self.rss = {}
        self.lock = threading.Lock()
        self.done = threading.Event()
        self.t0 = None
        self.byz = None
        self.notes = []
        self.info = []

    def ev(self, kind, node, extra=""):
        with self.lock:
            self.events.append((mono_ms(), kind, node, extra))

    def write_control(self):
        with open(self.control + ".tmp", "w") as f:
            f.write("dead " + " ".join(str(d) for d in sorted(self.dead)) + "\n")
        os.replace(self.control + ".tmp", self.control)

    def node_cmd(self, i, inc, timeout):
        c = self.cfg
        cmd = [EXE, "node", "--num", str(c.n), "--port", str(c.port),
               "--id", str(i), "--timeout", str(timeout),
               "--key", os.path.join(self.keys, f"node{i}.key"),
               "--pubkeys", os.path.join(self.keys, "pub.json"),
               "--outdir", os.path.join(self.dir, f"o{i}"),
               "--pool", str(c.pools[i]), "--dialwait", "120"]
        cmd += ["--seed", str(c.seed), "--inc", str(inc), "--big", str(c.big),
                "--gap", str(c.gap), "--maxbody", str(c.maxbody)]
        return cmd

    def start_node(self, i, timeout):
        inc = self.inc.get(i, -1) + 1
        self.inc[i] = inc
        out = open(os.path.join(self.dir, f"n{i}.{inc}.out"), "w")
        err = open(os.path.join(self.dir, f"n{i}.{inc}.err"), "w")
        cmd = self.node_cmd(i, inc, timeout)
        with open(os.path.join(self.dir, f"n{i}.{inc}.cmd"), "w") as f:
            f.write(" ".join(cmd) + "\n")
        env = dict(os.environ, LIVEBFT_PERSIST=str(self.cfg.persist[i]))
        p = subprocess.Popen(cmd, stdout=out, stderr=err, cwd=ROOT, preexec_fn=no_core,
                             env=env)
        out.close()
        err.close()
        self.procs[(i, inc)] = p
        self.ev("start", i, f"inc={inc} pid={p.pid}")

    def start_byz(self):
        c = self.cfg
        if c.byz == "none":
            return
        cmd = [EXE, "byz", "--num", str(c.n), "--port", str(c.port),
               "--control", self.control, "--seed", str(c.seed),
               "--time", str(c.length)]
        if c.byz == "keys":
            cmd += ["--keys", self.keys]
        out = open(os.path.join(self.dir, "byz.out"), "w")
        err = open(os.path.join(self.dir, "byz.err"), "w")
        self.byz = subprocess.Popen(cmd, stdout=out, stderr=err, cwd=ROOT, preexec_fn=no_core)
        out.close()
        err.close()

    def live_nodes(self):
        return [i for i in range(self.cfg.n)
                if i not in self.dead and i not in self.stopped
                and i not in self.restarting]

    def proc(self, i):
        return self.procs.get((i, self.inc[i]))

    def fault_stop(self, r, i):
        p = self.proc(i)
        dur = r.choice([0.5, 1, 2, 3, 5, 8, 12, 25])
        self.stopped[i] = mono_ms()
        self.ev("stop", i, f"dur={dur}")
        p.send_signal(signal.SIGSTOP)
        self.done.wait(dur)
        p.send_signal(signal.SIGCONT)
        self.ev("cont", i)
        del self.stopped[i]

    def fault_kill(self, r, i):
        p = self.proc(i)
        self.restarting.add(i)
        self.dead.add(i)
        self.killed.add((i, self.inc[i]))
        self.ev("kill", i, f"inc={self.inc[i]}")
        p.send_signal(signal.SIGKILL)
        p.wait()
        self.write_control()
        self.done.wait(r.choice([0.3, 1, 2, 4, 7]))
        self.dead.discard(i)
        self.write_control()
        port = self.cfg.port + i
        deadline = time.time() + 5
        while time.time() < deadline:
            try:
                with open(self.control + ".ack") as f:
                    held = f.read().split()[1:]
                ack_ok = str(i) not in held
            except Exception:
                ack_ok = self.byz is None
            if ack_ok:
                break
            time.sleep(0.05)
        if self.byz is not None:
            time.sleep(0.3)
        remaining = int(self.end_ms - mono_ms()) // 1000
        if remaining < 6 or self.done.is_set():
            self.ev("norestart", i)
            self.dead.add(i)
            self.write_control()
            self.restarting.discard(i)
            return
        self.start_node(i, remaining)
        self.restarting.discard(i)

    def fault_sskill(self, r, i):
        port = self.cfg.port + i
        side = r.choice(["sport", "dport"])
        self.ev("sskill", i, f"{side}")
        subprocess.run(["sudo", "-n", "ss", "-K", "state", "established",
                        f"( {side} = :{port} )"], capture_output=True, timeout=10)

    def faults(self):
        c = self.cfg
        r = c.frng
        workers = []
        if self.done.wait(r.uniform(5, 9)):
            return
        while mono_ms() < self.end_ms - 8000 and not self.done.is_set():
            workers = [w for w in workers if w.is_alive()]
            cands = self.live_nodes()
            busy = c.n - len(cands)
            if cands and busy < min(2, (c.n - 1) // 2 + (1 if c.n >= 5 else 0)):
                i = r.choice(cands)
                kinds = ["stop", "stop", "kill", "kill"]
                if SSKILL:
                    kinds += ["sskill", "sskill"]
                k = r.choice(kinds)
                fn = {"stop": self.fault_stop, "kill": self.fault_kill,
                      "sskill": self.fault_sskill}[k]
                fr = random.Random(r.random())
                w = threading.Thread(target=fn, args=(fr, i), daemon=True)
                w.start()
                workers.append(w)
            if self.done.wait(r.uniform(2, 7)):
                break
        for w in workers:
            w.join(timeout=20)

    def sample_rss(self):
        while not self.done.wait(0.5):
            for key, p in list(self.procs.items()):
                if p.poll() is not None:
                    continue
                try:
                    with open(f"/proc/{p.pid}/status") as f:
                        for line in f:
                            if line.startswith("VmRSS:"):
                                kb = int(line.split()[1])
                                self.rss.setdefault(key, []).append((mono_ms(), kb))
                except Exception:
                    pass

    def run(self):
        c = self.cfg
        os.makedirs(self.dir, exist_ok=True)
        subprocess.run([KEYGEN, "--num", str(c.n), "--outdir", self.keys],
                       capture_output=True, check=True)
        self.write_control()
        self.t0 = mono_ms()
        self.end_ms = self.t0 + (c.length + 3) * 1000
        for i in range(c.n):
            self.start_node(i, c.length)
        self.start_byz()
        rs = threading.Thread(target=self.sample_rss, daemon=True)
        rs.start()
        if c.mode == "faults":
            ft = threading.Thread(target=self.faults, daemon=True)
            ft.start()
        hard = self.t0 + (c.length + 40) * 1000
        while mono_ms() < hard:
            if all(p.poll() is not None for p in self.procs.values()) and \
                    mono_ms() > self.end_ms:
                break
            time.sleep(0.2)
        self.done.set()
        if c.mode == "faults":
            ft.join(timeout=30)
        for i in list(self.stopped):
            self.proc(i).send_signal(signal.SIGCONT)
        self.hung = []
        for key, p in self.procs.items():
            if p.poll() is None:
                self.hung.append(key)
                p.send_signal(signal.SIGABRT)
                try:
                    p.wait(5)
                except subprocess.TimeoutExpired:
                    p.kill()
                    p.wait()
        if self.byz is not None:
            try:
                self.byz.wait(15)
            except subprocess.TimeoutExpired:
                self.byz.kill()
                self.byz.wait()
                self.notes.append("byz did not exit")
        with open(os.path.join(self.dir, "events.txt"), "w") as f:
            for e in self.events:
                f.write(f"{e[0]} {e[1]} node={e[2]} {e[3]}\n")
            for key, series in sorted(self.rss.items()):
                f.write(f"rss n{key[0]}.{key[1]} " +
                        " ".join(f"{(t - self.t0) // 1000}:{kb // 1024}" for t, kb in series[::4]) +
                        "\n")

PROG = re.compile(r"^fuzz progress t=(\d+) node=(\d+) inc=(\d+) .* from=([\d,]+) ")
GAP = re.compile(r"^fuzz gap node=(\d+) inc=(\d+) src=(\d+) srcinc=(\d+) from=(\d+) to=(\d+) first=(\d)")
ID_LINE = re.compile(r"^node(\d+): id (\d+) in the directory")
LOST = re.compile(r"^event outbound-lost @ [^:]+:[^:]+:[^:]+: node(\d+) dest=(\d+)")
BAD_STDERR = re.compile(r"(?i)panic|uncaught|error|segmentation|abort|INTERNAL")

def judge(run):
    c = run.cfg
    fails = []
    stats = {}
    outs = {}
    for (i, inc), p in run.procs.items():
        with open(os.path.join(run.dir, f"n{i}.{inc}.out"), errors="replace") as f:
            outs[(i, inc)] = f.read().splitlines()
        with open(os.path.join(run.dir, f"n{i}.{inc}.err"), errors="replace") as f:
            err = f.read()
        killed = (i, inc) in run.killed
        rc = p.returncode
        if (i, inc) in run.hung and inc > 0 and not any(
                "finished setup" in ln for ln in outs[(i, inc)]):
            run.info.append(f"n{i}.{inc} still dialing in setup at the end (not a failure)")
            continue
        elif (i, inc) in run.hung:
            fails.append(f"n{i}.{inc} did not exit after its timeout (SIGABRT)")
        elif not killed and rc != 0:
            fails.append(f"n{i}.{inc} exit code {rc}")
        if err.strip() and (not killed or BAD_STDERR.search(err)):
            fails.append(f"n{i}.{inc} stderr: {err.strip().splitlines()[0][:200]}")
    for key, lines in outs.items():
        for ln in lines:
            if "FUZZ VIOLATION" in ln:
                fails.append(f"n{key[0]}.{key[1]}: {ln[:400]}")
                break
    for (i, inc), lines in outs.items():
        pl = [ln for ln in lines if ": PERSIST " in ln]
        if c.persist[i] == 0 and pl:
            fails.append(f"n{i}.{inc}: LIVEBFT_PERSIST=0 but {pl[0][:200]}")
        elif c.persist[i] == 1:
            for ln in pl:
                if ": marked:" not in ln and "nothing to mark" not in ln:
                    fails.append(f"n{i}.{inc}: {ln[:300]}")
                    break
            if any("finished setup" in ln for ln in lines) and len(pl) < 6:
                fails.append(f"n{i}.{inc}: LIVEBFT_PERSIST=1 but {len(pl)} PERSIST "
                             f"lines (6 expected)")
        for ln in lines:
            if ln.startswith("panic:") or "PANIC" in ln or "uncaught exception" in ln:
                fails.append(f"n{key[0]}.{key[1]}: {ln[:300]}")
                break
    if run.byz is not None:
        if run.byz.returncode not in (0, None):
            fails.append(f"byz exit code {run.byz.returncode}")
    entry_of = {}
    for (i, inc), lines in outs.items():
        for ln in lines:
            m = ID_LINE.match(ln)
            if m:
                entry_of[int(m.group(2))] = int(m.group(1))
                break
    lost = {}
    for (i, inc), lines in outs.items():
        s = set()
        for ln in lines:
            m = LOST.match(ln)
            if m:
                d = int(m.group(2))
                s.add(entry_of.get(d, d))
        lost[(i, inc)] = s
    gaps_bad = 0
    gaps_ok = 0
    for (d, dinc), lines in outs.items():
        for ln in lines:
            m = GAP.match(ln)
            if not m:
                continue
            src, sinc, first = int(m.group(3)), int(m.group(4)), int(m.group(7))
            legit = d in lost.get((src, sinc), set()) or (first == 1 and dinc > 0)
            if legit:
                gaps_ok += 1
            else:
                gaps_bad += 1
                if gaps_bad <= 3:
                    fails.append(f"unexplained gap at n{d}.{dinc}: {ln} "
                                 f"(n{src}.{sinc} has no outbound-lost to {d})")
    stats["gaps"] = f"{gaps_ok}ok/{gaps_bad}bad"
    stop_ms = {}
    for key, lines in outs.items():
        for ln in lines:
            if ln.startswith("event stopping"):
                stop_ms[key] = True
    if c.mode == "clean" and c.byz == "none":
        for key, lines in outs.items():
            for ln in lines:
                if ln.startswith("event stopping"):
                    break
                if ln.startswith("event outbound-lost") or ln.startswith("event inbound-closed"):
                    fails.append(f"clean run, n{key[0]}.{key[1]}: {ln[:200]}")
                    break
    stops = {}
    downs = {}
    marks = {}
    for ms, kind, node, extra in run.events:
        marks.setdefault(node, []).append(ms)
        if kind == "stop":
            stops.setdefault(node, []).append([ms, None])
        if kind == "cont":
            for s in stops.get(node, []):
                if s[1] is None:
                    s[1] = ms
    for v in stops.values():
        for s in v:
            if s[1] is None:
                s[1] = 1 << 62
    prog = {}
    for key, lines in outs.items():
        for ln in lines:
            m = PROG.match(ln)
            if m:
                prog.setdefault(key, []).append(
                    (int(m.group(1)), [int(x) for x in m.group(4).split(",")]))
    life = {}
    for (i, inc) in run.procs:
        st = [e[0] for e in run.events if e[1] == "start" and e[2] == i and e[3].startswith(f"inc={inc} ")]
        en = [e[0] for e in run.events if e[1] in ("kill",) and e[2] == i and e[3] == f"inc={inc}"]
        start = st[0] if st else run.t0
        ser = prog.get((i, inc))
        if ser:
            start = max(start, ser[0][0])
        life[(i, inc)] = (start, en[0] if en else None)

    def stopped_overlap(i, a, b):
        tot = 0
        for s, e in stops.get(i, []):
            tot += max(0, min(b, e) - max(a, s))
        return tot

    def quiet(i, a, b):
        if stopped_overlap(i, a - 7000, b) > 0:
            return False
        return all(not (a - 7000 <= m <= b) for m in marks.get(i, []))

    stalls = 0
    for key, series in prog.items():
        i = key[0]
        if not series:
            fails.append(f"n{i}.{key[1]} printed no progress")
            continue
        for (t1, _), (t2, _) in zip(series, series[1:]):
            if t2 - t1 - stopped_overlap(i, t1, t2) > 4000:
                stalls += 1
                if stalls <= 3:
                    fails.append(f"n{i}.{key[1]} stalled: no progress line for "
                                 f"{(t2 - t1) / 1000:.1f}s at +{(t1 - run.t0) / 1000:.1f}s")
    dead_pairs = 0
    alive_at = {}
    for key, (st, en) in life.items():
        alive_at.setdefault(key[0], []).append((st, en if en is not None else 1 << 62))
    endcut = run.t0 + (c.length - 1) * 1000
    for (d, dinc), series in prog.items():
        for a_idx in range(len(series)):
            ta, fa = series[a_idx]
            b_idx = next((k for k in range(a_idx, len(series)) if series[k][0] >= ta + 6000), None)
            if b_idx is None:
                break
            tb, fb = series[b_idx]
            if tb > endcut or not quiet(d, ta, tb):
                continue
            if ta < life[(d, dinc)][0] + 6000:
                continue
            for s in range(c.n):
                if not quiet(s, ta, tb):
                    continue
                if not any(st + 6000 <= ta and tb <= en for st, en in alive_at.get(s, [])):
                    continue
                if s in run.dead:
                    continue
                if fb[s] <= fa[s]:
                    dead_pairs += 1
                    if dead_pairs <= 3:
                        fails.append(f"liveness: n{d}.{dinc} took nothing from n{s} in "
                                     f"+{(ta - run.t0) / 1000:.1f}..+{(tb - run.t0) / 1000:.1f}s "
                                     f"({fa[s]} -> {fb[s]})")
    maxrss = 0
    for key, series in run.rss.items():
        if not series:
            continue
        kbs = [kb for _, kb in series]
        maxrss = max(maxrss, max(kbs))
        if max(kbs) > 3 * 1024 * 1024:
            fails.append(f"n{key[0]}.{key[1]} RSS {max(kbs) // 1024} MiB")
        n = len(kbs)
        if n >= 80:
            peak = max(kbs[: n // 2])
            q4 = sorted(kbs[4 * n // 5:])[(n - 4 * n // 5) // 2]
            if q4 > peak * 2 + 300 * 1024:
                fails.append(f"n{key[0]}.{key[1]} RSS grows: {peak // 1024} -> {q4 // 1024} MiB")
    stats["maxrss"] = f"{maxrss // 1024}MiB"
    total = 0
    for key, series in prog.items():
        if series:
            total += sum(series[-1][1])
    stats["recv"] = total
    stats["faults"] = sum(1 for e in run.events if e[1] in ("stop", "kill", "sskill"))
    cov = {"queue64": 0, "redial": 0, "replaced": 0, "nohello": 0,
           "overpending": 0, "badframe": 0, "foreign": 0}
    for lines in outs.values():
        for ln in lines:
            if "queue over" in ln and ln.startswith("event outbound-lost"):
                cov["queue64"] += 1
            elif "dialed" in ln and "again after" in ln:
                cov["redial"] += 1
            elif ln.startswith("event inbound-closed"):
                if "connected again" in ln or "has a newer connection" in ln:
                    cov["replaced"] += 1
                elif "no hello within" in ln:
                    cov["nohello"] += 1
                elif "waiting for a hello" in ln:
                    cov["overpending"] += 1
                elif "frame" in ln or "field" in ln:
                    cov["badframe"] += 1
        for ln in reversed(lines):
            m = re.search(r" foreign=(\d+) ", ln)
            if m and ln.startswith("fuzz progress"):
                cov["foreign"] += int(m.group(1))
                break
    stats["cov"] = ",".join(f"{k}:{v}" for k, v in cov.items())
    if total == 0:
        fails.append("no messages received at all")
    return fails, stats

def one_run(seed, args, k):
    cfg = Config(seed, args)
    d = os.path.join(OUT, f"run-{seed}")
    if os.path.exists(d):
        shutil.rmtree(d)
    run = Run(cfg, d)
    t = time.time()
    run.run()
    fails, stats = judge(run)
    if run.notes:
        fails += run.notes
    verdict = "PASS" if not fails else "FAIL"
    st = " ".join(f"{a}={b}" for a, b in stats.items())
    line = (f"run {k} seed={seed} {cfg.describe()} {st} "
            f"({time.time() - t:.0f}s) {verdict}")
    print(line, flush=True)
    for f in fails + run.info:
        print(f"    {f}", flush=True)
    if fails:
        extra = "".join(f" --{k} {v}" for k, v in
                        (("mode", args.mode), ("byz", args.byz), ("pool", args.pool),
                         ("persist", args.persist))
                        if v is not None)
        print(f"    reproduce: python3 fuzz/cluster.py --replay {seed}{extra}   (dir {d})", flush=True)
    with open(os.path.join(OUT, "verdicts.txt"), "a") as f:
        f.write(line + "\n")
        for x in fails:
            f.write(f"    {x}\n")
    if not fails and not args.keep:
        shutil.rmtree(d, ignore_errors=True)
    return not fails

def main():
    global SSKILL
    ap = argparse.ArgumentParser()
    ap.add_argument("--time", type=int, default=0, help="total seconds of runs")
    ap.add_argument("--runs", type=int, default=0)
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--replay", type=int, default=None)
    ap.add_argument("--pool", type=int, default=None,
                    help="every node's --pool (default: drawn from the seed)")
    ap.add_argument("--min-len", type=int, default=20)
    ap.add_argument("--max-len", type=int, default=60)
    ap.add_argument("--mode", choices=["clean", "faults"], default=None)
    ap.add_argument("--byz", choices=["none", "nokeys", "keys"], default=None)
    ap.add_argument("--persist", type=int, choices=[0, 1], default=None,
                    help="every node's LIVEBFT_PERSIST (default: drawn per node)")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--stop-on-fail", action="store_true")
    args = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    SSKILL = have_sskill()
    if not SSKILL:
        print("note: sudo -n ss -K not available: no connection kills", flush=True)
    if args.replay is not None:
        ok = one_run(args.replay, args, 0)
        sys.exit(0 if ok else 1)
    base = args.seed if args.seed is not None else int(time.time()) % 1000000
    t0 = time.time()
    k = 0
    nfail = 0
    while True:
        if args.runs and k >= args.runs:
            break
        if args.time and time.time() - t0 > args.time:
            break
        if not args.runs and not args.time and k >= 1:
            break
        ok = one_run(base + k, args, k)
        k += 1
        if not ok:
            nfail += 1
            if args.stop_on_fail:
                break
    print(f"done: {k} runs, {nfail} failed, {time.time() - t0:.0f}s", flush=True)
    sys.exit(1 if nfail else 0)

if __name__ == "__main__":
    main()
