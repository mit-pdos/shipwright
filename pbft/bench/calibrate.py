#!/usr/bin/env python3
'Profile calibration before a sweep: short runs of ours only, perf on two'

import argparse
import json
import pathlib
import shlex
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "tools"))
import perfcalib as pc

def sh(argv):
    return " ".join(shlex.quote(str(x)) for x in argv)

def bench_runs(a):
    out = pathlib.Path(a.outdir)
    perf = ["--perf-hosts"] + [str(h) for h in a.perf_hosts] + [
        "--perf-delay", str(a.perf_delay), "--perf-seconds", str(a.perf_seconds),
        "--perf-freq", str(a.perf_freq)]
    runs = []
    if a.bench == "ours":
        for size in a.sizes:
            req, rep = (int(x) for x in size.split("/"))
            label = "ours-null-%d-%d" % (req, rep)
            argv = [sys.executable, str(HERE / "oursbench.py"), "--clients", str(a.clients),
                    "--trial", "1", "--seconds", str(a.seconds), "--outdir", str(out),
                    "--server", a.server, "--app", "null", "--req-size", str(req),
                    "--rep-size", str(rep)] + perf
            if a.port:
                argv += ["--port", str(a.port)]
            runs.append((label, argv, out / label / ("%s-c%d-t1" % (label, a.clients))))
    else:
        extra = list(a.rest)
        if extra and extra[0] == "--":
            extra = extra[1:]
        argv = [sys.executable, str(HERE / "netbenchmon.py")] + extra + [
            "--server", a.server, "--outdir", str(out), "--label", "calib",
            "--clients", str(a.clients), "--trials", "1", "--seconds", str(a.seconds),
            "--append"] + perf
        runs.append(("calib", argv, out / ("calib-c%d-t1" % a.clients)))
    return runs

def profiles(a, runs):
    out = pathlib.Path(a.outdir) / "folded"
    res = []
    for label, _, d in runs:
        for h in a.perf_hosts:
            data = d / ("perf-host%d.data.gz" % h)
            exe = d / ("perf-host%d.exe" % h)
            res.append(("%s/host%d" % (label, h), data, exe,
                        out / ("%s-host%d.txt.gz" % (label, h))))
    return res

def leader_of(run_dir):
    for f, get in (("eval.json", lambda j: j.get("leader_host")),
                   ("monitor.json", lambda j: (j.get("monitor") or {}).get("leader_host"))):
        try:
            h = get(json.loads((run_dir / f).read_text()))
        except (OSError, ValueError):
            continue
        if h is not None:
            return h
    return None

def leader_weights(a, runs, counters):
    weights, roles = {}, {}
    for label, _, d in runs:
        labs = {h: "%s/host%d" % (label, h) for h in a.perf_hosts}
        labs = {h: l for h, l in labs.items() if l in counters}
        if not labs:
            continue
        leader, how = leader_of(d), "leader_host"
        if leader is None:
            leader = max(labs, key=lambda h: sum(counters[labs[h]].values()))
            how = "most samples"
        fol = [h for h in labs if h != leader]
        if leader in labs and fol:
            weights[labs[leader]] = 0.5
            for h in fol:
                weights[labs[h]] = 0.5 / len(fol)
        else:
            for h in labs:
                weights[labs[h]] = 1.0 / len(labs)
        roles[label] = {"leader": leader, "leader_by": how, "followers": fol,
                        "weights": {labs[h]: round(weights[labs[h]], 5) for h in labs}}
        print("calibrate: %s: leader host %s (%s), weight %s; followers %s"
              % (label, leader, how, weights.get(labs.get(leader), "-"), fol))
    return weights, roles

def cmd_run(a):
    out = pathlib.Path(a.outdir)
    runs = bench_runs(a)
    order = out / "order.txt"
    if a.dry_run:
        print("# calibration: %d run(s) of %d s at %d clients, perf on hosts %s "
              "from %s s after each replica's start for %s s at %d Hz"
              % (len(runs), a.seconds, a.clients, a.perf_hosts, a.perf_delay,
                 a.perf_seconds, a.perf_freq))
        print("# remote prerequisite on hosts %s (bsbench.py --setup and clientbench do it): %s"
              % (a.perf_hosts, pc.PERF_PREP))
        for label, argv, d in runs:
            print("\n# %s -> %s" % (label, d))
            print(sh(argv))
            print("# ... which runs, on the hosts:")
            sys.stdout.flush()
            subprocess.run(argv + ["--dry-run"], check=False)
        print("\n# then, here:")
        for label, data, exe, folded in profiles(a, runs):
            print(sh(pc.perf_script_argv(data, "<symfs: %s at $(cat %s)>" % (a.server, exe)))
                  + " | fold > " + str(folded))
        print(sh([sys.executable, str(HERE / "perfcalib.py"), "order", "--binary", a.server,
                  "--out", order, "--summary", out / "summary.json"]
                 + ["%s=%s" % (l, f) for l, _, _, f in profiles(a, runs)]))
        return 0
    out.mkdir(parents=True, exist_ok=True)
    if order.exists():
        print("calibrate: %s exists; kept" % order)
        return 0
    started = time.time()
    for label, argv, d in runs:
        if all((d / ("perf-host%d.data.gz" % h)).exists() for h in a.perf_hosts):
            print("calibrate: %s has its profiles; not run again" % d)
            continue
        if d.exists():
            shutil.rmtree(d)
        print("calibrate: %s" % sh(argv), flush=True)
        r = subprocess.run(argv)
        if r.returncode:
            print("calibrate: %s exited %d" % (label, r.returncode))
    inputs, info = [], {}
    for label, data, exe, folded in profiles(a, runs):
        log = data.with_name(data.name.replace(".data.gz", ".log"))
        info[label] = {"perf_data": str(data), "perf_log": log.read_text()[-400:] if log.exists() else None}
        if not data.exists():
            print("calibrate: no profile %s" % data)
            continue
        folded.parent.mkdir(parents=True, exist_ok=True)
        remote = exe.read_text().strip() if exe.exists() else ""
        n = pc.fold_perf_data(data, a.server, folded, remote or None)
        print("calibrate: %s: %d samples (%s)" % (label, n, folded))
        info[label]["samples_folded"] = n
        if n:
            inputs.append((label, pc.read_folded(folded)))
    if not inputs:
        sys.exit("calibrate: no profile was recorded; no ordering")
    weights, roles = leader_weights(a, runs, dict(inputs))
    syms, summary = pc.make_order(inputs, a.server, weights=weights)
    summary["roles"] = roles
    order.write_text("".join(s + "\n" for s in syms))
    summary.update({
        "order_file": str(order), "order_sha256": pc.sha256(order),
        "profiled_server": a.server, "bench": a.bench, "clients": a.clients,
        "sizes": a.sizes if a.bench == "ours" else None, "seconds": a.seconds,
        "perf": {"hosts": a.perf_hosts, "delay_s": a.perf_delay,
                 "seconds": a.perf_seconds, "freq_hz": a.perf_freq,
                 "record": "perf record -F %d -g -p <replica pid> (all threads, "
                           "frame pointers)" % a.perf_freq},
        "runs": {label: {"dir": str(d), "leader_host": leader_of(d)} for label, _, d in runs},
        "profiles": info, "elapsed_s": round(time.time() - started, 1),
    })
    for label, r in summary["runs"].items():
        if r["leader_host"] is not None and r["leader_host"] not in a.perf_hosts:
            print("calibrate: warning: %s's leader was host %s, not profiled"
                  % (label, r["leader_host"]))
    (out / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print("calibrate: %s: %d symbols (%d by self samples), sha256 %s; top: %s"
          % (order, len(syms), summary["symbols_by_self"], summary["order_sha256"][:16],
             ", ".join(t["symbol"] for t in summary["top"][:5])))
    return 0

def cmd_record(a):
    order = pathlib.Path(a.order)
    summ = {}
    if a.summary and pathlib.Path(a.summary).exists():
        summ = json.loads(pathlib.Path(a.summary).read_text())
    if a.source == "calibration":
        note = ("binary linked with a symbol ordering from a %s-client calibration run"
                % summ.get("clients", "?"))
    else:
        note = "binary linked with a saved symbol ordering (%s)" % a.source
    rec = {"note": note, "source": a.source,
           "order_file": str(order.resolve()), "order_sha256": pc.sha256(order),
           "order_symbols": sum(1 for l in order.open() if l.strip()),
           "server": str(pathlib.Path(a.server).resolve()),
           "server_sha256": pc.sha256(a.server),
           "profiled_server_sha256": summ.get("binary_sha256"),
           "calibration_summary": str(pathlib.Path(a.summary).resolve()) if summ else None,
           "recorded": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    d = pathlib.Path(a.sweep_dir)
    d.mkdir(parents=True, exist_ok=True)
    (d / "build.json").write_text(json.dumps(rec, indent=1) + "\n")
    print("calibrate: %s: %s; server %s, ordering %s"
          % (d / "build.json", note, rec["server_sha256"][:16], rec["order_sha256"][:16]))
    return 0

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--outdir", required=True)
    r.add_argument("--server", required=True)
    r.add_argument("--bench", choices=["ours", "netbench"], default="ours")
    r.add_argument("--clients", type=int, default=1600)
    r.add_argument("--sizes", nargs="+", default=["0/0", "1024/1024"])
    r.add_argument("--seconds", type=int, default=90)
    r.add_argument("--perf-hosts", type=int, nargs="+", default=[0, 1, 2, 3])
    r.add_argument("--perf-delay", type=float, default=40)
    r.add_argument("--perf-seconds", type=float, default=30)
    r.add_argument("--perf-freq", type=int, default=999)
    r.add_argument("--port", type=int, default=0)
    r.add_argument("--dry-run", action="store_true")
    r.add_argument("rest", nargs=argparse.REMAINDER)
    c = sub.add_parser("record")
    c.add_argument("--sweep-dir", required=True)
    c.add_argument("--order", required=True)
    c.add_argument("--server", required=True)
    c.add_argument("--summary")
    c.add_argument("--source", default="calibration")
    a = p.parse_args()
    if a.cmd == "run":
        a.server = str(pathlib.Path(a.server).resolve())
        return cmd_run(a)
    return cmd_record(a)

if __name__ == "__main__":
    sys.exit(main())
