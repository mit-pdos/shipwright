#!/usr/bin/env python3

"BFTSMART-COMPARE: our PBFT against BFT-SMaRt's DSN'14 micro-benchmarks."

import argparse
import csv
import gzip
import json
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import bftsmart2014keys
import clientbench as cb
import netbench as nb
from localbench import emit, percentile, read_samples

MODES = {
    "macs": ["--unsafe-macs", "--rsa-dir", "rsa"],
    "macs-rsa": ["--unsafe-macs", "--unsafe-rsa-requests", "--rsa-dir", "rsa"],
    "signed": [],
}
FIELDS = [
    "run", "mode", "replicas", "clients", "req", "rep", "trial", "seconds",
    "window_s", "ops_window", "throughput_ops", "lat_mean_ms", "lat_p50_ms",
    "lat_p99_ms", "fixed_client_ops", "bs_trimmed_mean_ms", "littles_law_ms",
    "steady", "replica_cpu_s", "replica_cpu_us_per_op", "replica_maxrss_kb",
    "failed", "note",
]

def bftsmart_trimmed_mean(values):
    v = sorted(values)
    k = len(v) // 10
    mid = v[k:len(v) - k]
    return statistics.fmean(mid) if mid else None

def fixed_client_lats(outdir, node, lo, hi):
    ops = cb.client_ops(outdir, node)
    if not ops:
        return []
    return [lat for t, lat in ops if lo <= t < hi]

def run_one(args, mode, req, rep, clients, trial, index):
    R = args.replicas
    n = R + clients
    name = "%s-r%d-%d-%d-c%d-t%d" % (mode, R, req, rep, clients, trial)
    outdir = pathlib.Path(args.outdir) / name
    shutil.rmtree(outdir, ignore_errors=True)
    outdir.mkdir(parents=True)
    port = args.port + (index % 4) * 1000
    book = ["127.0.0.1:%d" % (port + i) for i in range(n)]
    (outdir / "addrbook.json").write_text(json.dumps(book) + "\n")
    subprocess.run([args.keygen, "--num", str(n), "--outdir",
                    str(outdir / "keys")], check=True,
                   stdout=subprocess.DEVNULL)
    if mode.startswith("macs"):
        bftsmart2014keys.generate(outdir / "rsa", n, R, mode == "macs-rsa")
    capacity = args.capacity or args.allotment * n + 1
    flags = [
        "--num", str(n), "--clients", str(clients),
        "--addrbook", "addrbook.json", "--pubkeys", "keys/pub.json",
        "--timeout", str(args.seconds), "--cduration", str(args.cduration),
        "--vduration0", str(args.vduration0), "--capacity", str(capacity),
        "--allotment", str(args.allotment), "--period", str(args.period),
        "--window", str(args.log_window), "--outdir", ".",
        "--null", "--req-size", str(req), "--rep-size", str(rep),
        "--nsamples", str(100 * 1000 * 1000), "--sparse-clients",
    ] + MODES[mode]
    limit = args.seconds + args.grace
    procs = {}

    def start(i, pool, timed):
        f = flags + (["--pool", str(pool)] if pool else [])
        argv = ["timeout", "-s", "KILL", str(limit)]
        if timed:
            argv += ["/usr/bin/time", "-f", "%e %U %S %M", "-o",
                     "node%d.time" % i]
        argv += [os.path.abspath(args.server), "--id", str(i), "--key",
                 "keys/node%d.key" % i] + f
        out = open(outdir / ("node%d.out" % i), "wb")
        err = open(outdir / ("node%d.err" % i), "wb")
        procs[i] = (subprocess.Popen(argv, cwd=outdir, stdout=out, stderr=err,
                                     stdin=subprocess.DEVNULL), out, err)

    emit("%s: %d replicas, %d clients, %d/%d bytes, %s, %d s"
         % (name, R, clients, req, rep, mode, args.seconds))
    started = time.time()
    for i in range(R):
        start(i, args.pool, True)
    deadline = time.time() + 60
    while time.time() < deadline:
        if all(b"listening for TCP" in (outdir / ("node%d.out" % i)).read_bytes()
               for i in range(R)):
            break
        time.sleep(0.2)
    time.sleep(args.client_delay)
    for i in range(R, n):
        start(i, args.client_pool, False)
    killed = []
    for i, (p, out, err) in procs.items():
        try:
            p.wait(timeout=max(1, started + limit + 30 - time.time()))
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            killed.append(i)
        out.close()
        err.close()
    wall = time.time() - started
    shutil.rmtree(outdir / "keys", ignore_errors=True)
    shutil.rmtree(outdir / "rsa", ignore_errors=True)
    run = {"label": mode, "run": name, "trial": trial, "replicas": R,
           "clients": clients, "pool": args.pool, "seconds": args.seconds,
           "killed": killed}
    row = cb.row_of(args, outdir, run)
    per = {}
    for j in range(clients):
        ops = cb.client_ops(outdir, R + j)
        if ops:
            per[j] = sorted(ops)
    out = {"run": name, "mode": mode,
           "replicas": R, "clients": clients,
           "req": req, "rep": rep, "trial": trial, "seconds": args.seconds,
           "wall_s": round(wall, 1), "capacity": capacity,
           "period": args.period, "window": args.log_window,
           "pool": args.pool}
    for k in ("window_s", "ops_window", "throughput_ops", "lat_mean_ms",
              "lat_p50_ms", "lat_p99_ms", "steady", "replica_cpu_s",
              "replica_cpu_us_per_op", "replica_maxrss_kb", "failed", "note"):
        out[k] = row.get(k, "")
    if per:
        t0 = statistics.median(ops[0][0] for ops in per.values())
        lo = t0 + args.ramp_up * 1e6
        hi = t0 + (args.seconds - args.ramp_down) * 1e6
        lats = fixed_client_lats(outdir, R, lo, hi)
        out["fixed_client_ops"] = len(lats)
        tm = bftsmart_trimmed_mean(lats) if lats else None
        out["bs_trimmed_mean_ms"] = "%.3f" % tm if tm is not None else ""
    tp = float(out["throughput_ops"] or 0)
    out["littles_law_ms"] = "%.3f" % (clients / tp * 1000) if tp else ""
    for i in range(n):
        for ext in ("out", "err", "dat"):
            f = outdir / ("node%d.%s" % (i, ext))
            if not f.exists():
                continue
            if i <= R or args.keep_logs:
                if ext != "err" or f.stat().st_size > 0:
                    with open(f, "rb") as src, gzip.open(str(f) + ".gz", "wb") as dst:
                        shutil.copyfileobj(src, dst)
            f.unlink()
        for f in outdir.glob("*%d.prof" % i):
            if f.stat().st_size == 0:
                f.unlink()
    (outdir / "run.json").write_text(json.dumps(dict(run, **out), indent=1) + "\n")
    emit("%s: %s ops/s, mean %s ms, p99 %s ms, BFT-SMaRt trimmed mean %s ms "
         "(fixed client, %s ops), Little %s ms, replica CPU %s us/op%s"
         % (name, out["throughput_ops"], out["lat_mean_ms"], out["lat_p99_ms"],
            out.get("bs_trimmed_mean_ms", ""), out.get("fixed_client_ops", ""),
            out["littles_law_ms"], out["replica_cpu_us_per_op"],
            " FAILED: " + str(out["note"]) if int(out["failed"] or 0) else ""))
    with open(pathlib.Path(args.outdir) / "results.jsonl", "a") as f:
        f.write(json.dumps(out) + "\n")
    return out

def from_clientbench(args):
    out_rows = []
    for d in args.from_clientbench:
        d = pathlib.Path(d)
        try:
            mode, req, rep = d.name.rsplit("-", 2)
            req, rep = int(req), int(rep)
        except ValueError:
            continue
        for rj in sorted(d.glob("*/run.json")):
            run = json.loads(rj.read_text())
            a = argparse.Namespace(ramp_up=run.get("ramp_up", args.ramp_up),
                                   ramp_down=run.get("ramp_down", args.ramp_down))
            row = cb.row_of(a, rj.parent, run)
            R, C = run["replicas"], run["clients"]
            out = {"run": run["run"], "mode": mode, "replicas": R, "clients": C,
                   "req": req, "rep": rep, "trial": run["trial"],
                   "seconds": run["seconds"]}
            for k in ("window_s", "ops_window", "throughput_ops", "lat_mean_ms",
                      "lat_p50_ms", "lat_p99_ms", "steady", "replica_cpu_s",
                      "replica_cpu_us_per_op", "replica_maxrss_kb", "failed",
                      "note"):
                out[k] = row.get(k, "")
            per = [sorted(o) for o in (cb.client_ops(rj.parent, R + j)
                                       for j in range(C)) if o]
            if per:
                t0 = statistics.median(o[0][0] for o in per)
                lats = fixed_client_lats(rj.parent, R, t0 + a.ramp_up * 1e6,
                                         t0 + (run["seconds"] - a.ramp_down) * 1e6)
                out["fixed_client_ops"] = len(lats)
                tm = bftsmart_trimmed_mean(lats) if lats else None
                out["bs_trimmed_mean_ms"] = "%.3f" % tm if tm is not None else ""
            tp = float(out["throughput_ops"] or 0)
            out["littles_law_ms"] = "%.3f" % (C / tp * 1000) if tp else ""
            out_rows.append(out)
    with open(pathlib.Path(args.outdir) / "results.jsonl", "w") as f:
        for r in out_rows:
            f.write(json.dumps(r) + "\n")
    write_report(args)

def write_report(args):
    rows = []
    p = pathlib.Path(args.outdir) / "results.jsonl"
    if p.exists():
        rows = [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
    with open(pathlib.Path(args.outdir) / "results.csv", "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    L = ["bftsmartcompare: %s (local, one host)" % args.outdir, "",
         "%-9s %3s %5s %10s %10s %9s %9s %9s %10s %9s %9s" % (
             "mode", "R", "C", "req/rep", "ops/s", "mean ms", "p99 ms",
             "BS-trim", "Little ms", "cpu us/op", "failed")]
    for r in sorted(rows, key=lambda r: (r["mode"], r["req"], r["clients"],
                                         r["trial"])):
        L.append("%-9s %3d %5d %10s %10s %9s %9s %9s %10s %9s %9s" % (
            r["mode"], r["replicas"], r["clients"],
            "%d/%d" % (r["req"], r["rep"]), r["throughput_ops"],
            r["lat_mean_ms"], r["lat_p99_ms"], r.get("bs_trimmed_mean_ms", ""),
            r["littles_law_ms"], r["replica_cpu_us_per_op"], r["failed"]))
    (pathlib.Path(args.outdir) / "summary.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L))

BFTSMART_COLOR = "#3A78B5"
PAIRINGS = {"sig0": (False, "macs", "signed"), "sig1": (True, "macs-rsa", "signed")}

def read_bftsmart(paths, replicas):
    out = []
    for p in paths:
        for line in pathlib.Path(p).read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if (not r.get("ok") or r.get("mode") != "bft" or r.get("n") != replicas
                    or not r.get("throughput") or r.get("replica_cpus")):
                continue
            out.append((bool(r.get("sigs")), r["req"], r["rep"], r["clients"],
                        r["throughput"], r["lat_avg_ms"], r["littles_law_ms"],
                        bool(r.get("client_bound"))))
    return out

def read_stalled(outdir):
    p = pathlib.Path(outdir) / "results.jsonl"
    out = {}
    if p.exists():
        for line in p.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r.get("stalled"):
                    out.setdefault((r["mode"], r["req"], r["rep"]), set()).add(r["clients"])
    return out

def read_ours(outdir):
    p = pathlib.Path(outdir) / "results.jsonl"
    out = []
    if not p.exists():
        return out
    for line in p.read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if (r.get("stalled") or str(r.get("failed", "0")) not in ("0", "", "False")
                or not r.get("throughput_ops") or "-q" in r["run"].split("-t")[-1]):
            continue
        tm = r.get("bs_trimmed_mean_ms") or ""
        out.append((r["mode"], r["req"], r["rep"], r["clients"],
                    float(r["throughput_ops"]), float(r["lat_mean_ms"]),
                    float(tm) if tm else None, bool(r.get("client_bound"))))
    return out

def sweep_points(samples, bound=None):
    by = {}
    for x in samples:
        c, t, l = x[:3]
        if l is not None:
            by.setdefault(c, []).append((t, l))
            if bound is not None and len(x) > 3 and x[3]:
                bound.add(c)
    st = lambda xs: (statistics.median(xs), min(xs), max(xs))
    return [(c, len(by[c]), st([t for t, _ in by[c]]), st([l for _, l in by[c]]))
            for c in sorted(by)]

def draw_curve(ax, bp, pts, color, label, dashed=False, bound=()):
    import matplotlib.patches
    import matplotlib.path
    boxes = [bp.box(tp[1] / 1e3, tp[2] / 1e3, lat[1], lat[2])
             for _, _, tp, lat in pts]
    polys = [bp.hull(a + b) for a, b in zip(boxes, boxes[1:])] or boxes
    verts, codes = [], []
    for poly in polys:
        if len(poly) < 3:
            continue
        verts += poly + [poly[0]]
        codes += ([matplotlib.path.Path.MOVETO]
                  + [matplotlib.path.Path.LINETO] * (len(poly) - 1)
                  + [matplotlib.path.Path.CLOSEPOLY])
    if verts:
        ax.add_patch(matplotlib.patches.PathPatch(
            matplotlib.path.Path(verts, codes), facecolor=color, alpha=0.2, lw=0))
    ax.plot([tp[0] / 1e3 for _, _, tp, _ in pts], [lat[0] for *_, lat in pts],
            "o--" if dashed else "o-", color=color, label=label)
    hb = [(tp[0] / 1e3, lat[0]) for c, _, tp, lat in pts if c in bound]
    if hb:
        ax.plot([x for x, _ in hb], [y for _, y in hb], "o", mfc="white", mec=color,
                ms=4.5, zorder=5)
    for i, (c, _, tp, lat) in enumerate(pts):
        ax.annotate("%d" % c, (tp[0] / 1e3, lat[0]), textcoords="offset points",
                    xytext=(3, -3) if i == 0 else (-3, 3),
                    ha="left" if i == 0 else "right",
                    va="top" if i == 0 else "baseline", fontsize=6, color=color)

def plot(args):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import benchplot as bp
    ours = read_ours(args.outdir)
    bs = read_bftsmart(args.bftsmart or [], args.replicas)
    out = pathlib.Path(args.outdir) / "plots"
    out.mkdir(parents=True, exist_ok=True)
    sizes = sorted({(r[1], r[2]) for r in ours})
    written = []
    for req, rep in sizes:
        for pname, (sigs, mode, ref) in PAIRINGS.items():
            for lname in ("mean", "trim"):
                curves = []
                b = [(r[3], r[4], r[5] if lname == "trim" else r[6], r[7])
                     for r in bs if r[0] == sigs and (r[1], r[2]) == (req, rep)]
                if b:
                    bb = set()
                    curves.append(("BFT-SMaRt 2014, useSignatures=%d%s" % (
                        int(sigs), "" if lname == "trim" else " (Little's law)"),
                        sweep_points(b, bb), BFTSMART_COLOR, False, bb))
                for m, color, dashed in ((mode, bp.OURS_COLORS[0], False),
                                         (ref, bp.OURS_COLORS[1], True)):
                    o = [(r[3], r[4], r[6] if lname == "trim" else r[5], r[7])
                         for r in ours if r[0] == m and (r[1], r[2]) == (req, rep)]
                    if o:
                        ob = set()
                        curves.append(("ours, %s" % m, sweep_points(o, ob), color,
                                       dashed, ob))
                if not any(c[1] for c in curves):
                    continue
                plt.rcParams.update(bp.PAPER_RC)
                fig, ax = plt.subplots(figsize=(bp.PAPER_WIDTH, 2.3))
                rows = []
                for label, pts, color, dashed, bound in curves:
                    if pts:
                        draw_curve(ax, bp, pts, color, label, dashed, bound)
                    for c, n, tp, lat in pts:
                        rows.append([label, c, n] + ["%.2f" % v for v in tp + lat]
                                    + [int(c in bound)])
                ax.set_xlabel("throughput (k ops/s)")
                ax.set_ylabel("latency (ms, %s)" % (
                    "mean" if lname == "mean" else "one client, 10%-trimmed"))
                if args.logy:
                    ax.set_yscale("log")
                else:
                    ax.set_ylim(bottom=0)
                ax.set_xlim(left=0)
                ax.grid(alpha=0.3)
                stalled = sorted(read_stalled(args.outdir).get((mode, req, rep), ()))
                if stalled:
                    ax.text(0.98, 0.02, "ours, %s: %s clients stalled\n(no replies until the 100 s view change)"
                            % (mode, ", ".join(map(str, stalled))), transform=ax.transAxes,
                            ha="right", va="bottom", fontsize=5.5, color=bp.OURS_COLORS[0])
                ax.legend(loc="upper left", frameon=False)
                name = "%d-%d-%s-%s" % (req, rep, pname, lname)
                bp.save_paper(fig, out, name)
                with open(out / (name + ".csv"), "w", newline="") as f:
                    w = csv.writer(f)
                    w.writerow(["system", "clients", "trials", "tput_median",
                                "tput_min", "tput_max", "lat_median_ms",
                                "lat_min_ms", "lat_max_ms", "client_bound"])
                    w.writerows(rows)
                written.append(name)
    print("bftsmartcompare: plots in %s: %s" % (out, ", ".join(written) or "none"))

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--outdir", default="bench/bftsmart-local")
    p.add_argument("--server", default=".lake/build/bin/server")
    p.add_argument("--keygen", default="../framework/.lake/build/bin/keygen")
    p.add_argument("--local", action="store_true",
                   help="run every node on this host (the only mode here)")
    p.add_argument("--replicas", type=int, default=4)
    p.add_argument("--clients", nargs="+", type=int, default=[1, 10, 50, 200])
    p.add_argument("--sizes", nargs="+", default=["0/0", "1024/1024"],
                   help="request/reply sizes in bytes")
    p.add_argument("--modes", nargs="+", default=["macs"],
                   choices=sorted(MODES))
    p.add_argument("--points", nargs="*", default=None,
                   help="explicit mode:req/rep:clients points, in place of "
                   "the --modes x --sizes x --clients matrix")
    p.add_argument("--trials", type=int, default=1)
    p.add_argument("--seconds", type=int, default=30)
    p.add_argument("--ramp-up", type=float, default=8)
    p.add_argument("--ramp-down", type=float, default=4)
    p.add_argument("--cooldown", type=int, default=3)
    p.add_argument("--pool", type=int, default=1)
    p.add_argument("--client-pool", type=int, default=0)
    p.add_argument("--port", type=int, default=21000)
    p.add_argument("--cduration", type=int, default=1000)
    p.add_argument("--vduration0", type=int, default=100000)
    p.add_argument("--allotment", type=int, default=16)
    p.add_argument("--capacity", type=int, default=0,
                   help="0: allotment x nodes + 1, the least the deployment "
                   "condition allows")
    p.add_argument("--period", type=int, default=10 ** 8)
    p.add_argument("--window", dest="log_window", type=int,
                   default=2 * 10 ** 8)
    p.add_argument("--grace", type=int, default=30)
    p.add_argument("--client-delay", type=float, default=2.0)
    p.add_argument("--keep-logs", action="store_true")
    p.add_argument("--append", action="store_true")
    p.add_argument("--report-only", action="store_true")
    p.add_argument("--from-clientbench", nargs="+", metavar="DIR",
                   help="measure clientbench.py runs (DIRs named "
                   "<mode>-<req>-<rep>) both ways, in place of running")
    p.add_argument("--bftsmart", nargs="*", metavar="JSONL",
                   help="BFT-SMaRt's results to draw beside ours "
                   "(bft-smart-repl/bench.py's results/*.jsonl)")
    p.add_argument("--plot-only", action="store_true",
                   help="only redraw the plots from the results in --outdir")
    p.add_argument("--logy", action="store_true", help="log latency axis")
    args = p.parse_args()
    pathlib.Path(args.outdir).mkdir(parents=True, exist_ok=True)
    if args.plot_only:
        plot(args)
        return 0
    if args.from_clientbench:
        from_clientbench(args)
        plot(args)
        return 0
    if args.report_only:
        write_report(args)
        plot(args)
        return 0
    if args.replicas < 4 or args.replicas % 3 != 1:
        sys.exit("bftsmartcompare: %d replicas is not 3f+1" % args.replicas)
    if args.points:
        points = []
        for spec in args.points:
            mode, size, c = spec.split(":")
            req, rep = (int(x) for x in size.split("/"))
            points.append((mode, req, rep, int(c)))
    else:
        points = [(m, *(int(x) for x in s.split("/")), c)
                  for m in args.modes for s in args.sizes for c in args.clients]
    done = set()
    jl = pathlib.Path(args.outdir) / "results.jsonl"
    if args.append and jl.exists():
        done = {json.loads(l)["run"] for l in jl.read_text().splitlines()
                if l.strip()}
    args.keygen = os.path.abspath(args.keygen)
    index = 0
    for t in range(1, args.trials + 1):
        for mode, req, rep, c in points:
            name = "%s-r%d-%d-%d-c%d-t%d" % (
                mode, args.replicas, req, rep, c, t)
            if name in done:
                continue
            run_one(args, mode, req, rep, c, t, index)
            index += 1
            time.sleep(args.cooldown)
    write_report(args)
    plot(args)
    return 0

if __name__ == "__main__":
    sys.exit(main())
