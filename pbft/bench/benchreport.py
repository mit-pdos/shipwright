#!/usr/bin/env python3

'The text reports of the client benchmarks, from their raw data.'

import argparse
import datetime
import json
import os
import pathlib
import statistics
import subprocess
import sys

import sweepdata

HERE = pathlib.Path(__file__).resolve().parent
PKG = HERE.parent

def rel(p):
    try:
        return os.path.relpath(p, PKG)
    except ValueError:
        return str(p)

def med_range(xs):
    return statistics.median(xs), min(xs), max(xs)

def fmt_mr(t, unit="", nd=1):
    m, lo, hi = t
    return "%.*f%s [%.*f, %.*f]" % (nd, m, unit, nd, lo, nd, hi)

def hosts_lines(hosts, title):
    L = [title]
    if not hosts:
        return L + ["  (no hosts.json)"]
    kinds = {}
    for h in hosts:
        key = (h.get("instance_type") or "?", h.get("cpu", "?"),
               str(h.get("cores", "?")), str(h.get("mem_mb", "?")),
               h.get("os", "?"), h.get("kernel", "?"))
        kinds.setdefault(key, []).append(h.get("private_ip", "?"))
    for (it, cpu, cores, mem, os_, kern), ips in kinds.items():
        L.append("  %d x %s: %s, %s vCPUs, %s MB, %s, kernel %s"
                 % (len(ips), it, cpu, cores, mem, os_, kern))
        L.append("    private IPs: %s" % ", ".join(ips))
    return L

def kv_lines(d, indent="  "):
    if not d:
        return [indent + "(none)"]
    L = []
    for k, v in d.items():
        if isinstance(v, (dict, list)):
            v = json.dumps(v, sort_keys=True)
        L.append("%s%s: %s" % (indent, k, v))
    return L

def plot(args_list):
    out = subprocess.run([sys.executable, str(HERE / "benchplot.py")] + args_list,
                         stdout=subprocess.PIPE, text=True, check=True).stdout
    return out

def network_lines(data, extra=""):
    net = data.get("network")
    if net:
        d = pathlib.Path(net["dir"])
        lines = net["text"].rstrip().splitlines() + ["  (raw: %s)" % rel(d / "network.json")]
        if net.get("pairs") is not None:
            last = net["pairs"]
            lines += ["Every pair of hosts (netpairs.py): " +
                      (last[len("summary: "):] if last else "?"),
                      "  (raw: %s)" % rel(d / "netpairs.json")]
        return lines
    for d in ((pathlib.Path(extra),) if extra else ()):
        f = d / "network.txt"
        if f.exists():
            lines = f.read_text().rstrip().splitlines() + [
                "  (raw: %s)" % rel(d / "network.json")]
            pairs = d / "netpairs.txt"
            if pairs.exists():
                last = pairs.read_text().rstrip().splitlines()[-1:]
                lines += ["Every pair of hosts (netpairs.py): " +
                          (last[0][len("summary: "):] if last else "?"),
                          "  (raw: %s)" % rel(d / "netpairs.json")]
            return lines
    return ["Network: not measured (no network.txt)"]

def notes_lines(path):
    if not path:
        return []
    try:
        return ["", pathlib.Path(path).read_text().rstrip()]
    except OSError:
        return []

LAT_STATS = [("mean", "lat_mean_ms"), ("min", "lat_min_ms"),
             ("median", "lat_p50_ms"), ("p75", "lat_p75_ms"),
             ("p90", "lat_p90_ms"), ("p99", "lat_p99_ms"),
             ("p99.9", "lat_p999_ms"), ("max", "lat_max_ms")]

def latency_stats_lines(by):
    L = ["Latency (ms) of the operations in the window, each statistic the "
         "median over the trials:",
         "%7s %6s " % ("clients", "trials") +
         " ".join("%9s" % name for name, _ in LAT_STATS)]
    for c in sorted(by):
        cells = []
        for _, key in LAT_STATS:
            xs = [float(r[key]) for r in by[c] if r.get(key)]
            cells.append("%9.2f" % statistics.median(xs) if xs else "%9s" % "-")
        L.append("%7d %6d " % (c, len(by[c])) + " ".join(cells))
    return L

def monitor_lines(mons, by):
    pts = {}
    for c, rs in by.items():
        ms = [m.get("monitor") for m in (mons.get(r["run"]) for r in rs) if m and m.get("monitor")]
        if ms:
            pts[c] = ms
    if not pts:
        return ["", "(No per-host monitoring: these runs predate netbenchmon.py.)"]

    def med(ms, f):
        v = [x for x in (f(m) for m in ms) if x is not None]
        return statistics.median(v) if v else None

    def pct(x):
        return "-" if x is None else "%.0f%%" % x

    def ltx(m):
        h = m.get("leader_host")
        return (m.get("hosts") or {}).get(str(h), (m.get("hosts") or {}).get(h, {})).get("tx_mbs") \
            if h is not None else None
    L = ["", "Load during the window (mon.py on every host, each statistic the median over the "
         "trials): thread: the replicas' busiest server thread (% of a core, the max over "
         "replicas of its window mean), replica: the busiest replica host's CPU, client CPU: "
         "the busiest client host's (* above 70% in some trial), leader tx: the leader host's "
         "(the replica host sending the most) network send rate; CB: client-bound, no replica "
         "saturated (thread and host below 90%) in some trial, so the servers had capacity "
         "left; SAT: saturated in every trial.",
         "%7s %6s  %8s  %8s  %11s  %14s  %6s  %s" % (
             "clients", "trials", "thread", "replica", "client CPU", "leader tx MB/s",
             "bound", "saturated replicas")]
    for c in sorted(pts):
        ms = pts[c]
        cb = [m.get("client_bound") for m in ms]
        bound = "CB" if any(b is True for b in cb) else "SAT" if cb and all(b is False for b in cb) else "?"
        busy = any(m.get("client_hosts_busy") for m in ms)
        tx = med(ms, ltx)
        sat = sorted({h for m in ms for h in (m.get("replicas_saturated") or [])})
        L.append("%7d %6d  %8s  %8s  %11s  %14s  %6s  %s" % (
            c, len(ms), pct(med(ms, lambda m: m.get("replica_thread_max"))),
            pct(med(ms, lambda m: m.get("replica_cpu_max"))),
            pct(med(ms, lambda m: m.get("client_cpu_max"))) + ("*" if busy else ""),
            "-" if tx is None else "%.1f" % tx, bound,
            " ".join("host%s" % h for h in sat) or "-"))
    return L

def sweep(args):
    dpath = pathlib.Path(args.data) if args.data else sweepdata.path_of(args.raw)
    data = sweepdata.load(dpath)
    if data is None:
        sys.exit("benchreport: no sweep data file (version %d) at %s: run "
                 "clientbench.py --report-only (make netbench-data)"
                 % (sweepdata.DATA_VERSION, dpath))
    raw = pathlib.Path(data["raw"])
    rows = sweepdata.rows(data)
    mons = {r["run"]: r["monitor"] for r in data["runs"]}
    out = pathlib.Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    cfg = data.get("config") or {}
    trials, secs = cfg.get("trials", "?"), cfg.get("seconds", "?")
    ramp = cfg.get("ramp_up", 15)
    per = {}
    for r in rows:
        per.setdefault(int(r["clients"]), set()).add(r["trial"])
    clients_run = cfg.get("clients", [])
    if per:
        trials = max(len(t) for t in per.values())
        clients_run = ([c for c in clients_run if c in per]
                       + sorted(c for c in per if c not in clients_run))
    R = cfg.get("replicas", 7)
    H = cfg.get("client_hosts") or "?"
    try:
        H = len(cfg.get("client_host_ids") or []) or H
    except TypeError:
        pass
    plot(["sweep", "--out", str(out),
          "--title", "ours: %s replicas, clients on %s hosts, %s x %s s a point"
          " (median, and p99)" % (R, H, trials, secs),
          str(dpath)])
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    L = ["OUR PBFT UNDER INCREASING LOAD: THROUGHPUT AGAINST LATENCY", "",
         "Generated %s by `make netbench` (benchreport.py sweep) from "
         "the raw data in %s (as %s holds it)." % (now, rel(raw), rel(dpath)), "",
         "1. WHAT WAS RUN", "",
         "%s replicas, each on a dedicated host, and C clients co-located on "
         "the %s other hosts (round-robin), for C in %s (in that order); each point %s trials of "
         "%s s, trials outermost.  Every node dials the others at their "
         "private IP addresses.  A client is the server's --clients node "
         "running the closed-loop payments workload: one ed25519-signed "
         "payment outstanding, the next issued when f+1 replicas have replied "
         "with its result.  Throughput: operations notified in the window "
         "[t0 + %s s, t0 + %s s] (t0: the clients' median first "
         "notification; fixed, so that commits that stop count as the low "
         "throughput they are) over its length; latency: the mean end-to-end "
         "(issue to notification) latency of those operations."
         % (R, H, " ".join(str(c) for c in clients_run), trials, secs,
            ramp, (secs - ramp) if isinstance(secs, int) else "?"), "",
         "2. RESULTS", ""]
    by = {}
    for r in rows:
        if r["failed"] == "0" and r["throughput_ops"]:
            by.setdefault(int(r["clients"]), []).append(r)
    L.append("%7s %6s  %-30s  %-28s  %10s  %10s" % (
        "clients", "trials", "throughput ops/s med [min,max]",
        "mean latency ms med [min,max]", "p99 ms med", "CPU us/op"))
    for c in sorted(by):
        rs = by[c]
        tp = med_range([float(r["throughput_ops"]) for r in rs])
        lat = med_range([float(r["lat_mean_ms"]) for r in rs])
        p99 = statistics.median(float(r["lat_p99_ms"]) for r in rs)
        cpu = [float(r["replica_cpu_us_per_op"]) for r in rs
               if r["replica_cpu_us_per_op"]]
        L.append("%7d %6d  %-30s  %-28s  %10.2f  %10s" % (
            c, len(rs), fmt_mr(tp), fmt_mr(lat, nd=2), p99,
            "%.0f" % statistics.median(cpu) if cpu else "-"))
    L += ["", "(CPU us/op: the %s replicas' CPU time over the whole run, from "
          "/usr/bin/time, over the operations of the whole run.)" % R, ""]
    L += latency_stats_lines(by)
    L += monitor_lines(mons, by)
    L += ["", "Every trial:"]
    for r in sorted(rows, key=lambda r: (int(r["clients"]), int(r["trial"]))):
        L.append("  %4s clients, trial %s: %s ops/s, mean %s ms, median %s, "
                 "p99 %s, replica CPU %s us/op%s"
                 % (r["clients"], r["trial"], r["throughput_ops"] or "-",
                    r["lat_mean_ms"] or "-", r["lat_p50_ms"] or "-",
                    r["lat_p99_ms"] or "-", r["replica_cpu_us_per_op"] or "-",
                    "" if r["failed"] == "0" else "  [FAILED: %s]" % r["note"]))
    L += ["", "Plot (benchplot.py sweep): %s/sweep.pdf (.svg, .png) -- "
          "mean latency on the y axis (ms, linear) against throughput on the "
          "x axis (k ops/s): the median of each point (over the trials), "
          "dots joined in order of clients, and an open dot at each point's "
          "p99 latency (median over the trials), a thin vertical line from "
          "the median dot up to it; %s/sweep.csv holds the numbers drawn." % (rel(out), rel(out)),
          "", "3. CONFIGURATION", "",
          "  clientbench flags: " + json.dumps(
              {k: v for k, v in cfg.items() if k != "addrbook"}, sort_keys=True)]
    build = data.get("build")
    if build:
        L += ["  server: %s (sha256 %s; ordering %s, sha256 %s)" % (
            build.get("note"), (build.get("server_sha256") or "?")[:16],
            build.get("order_file"), (build.get("order_sha256") or "?")[:16])]
    sw = data.get("software")
    if sw:
        L += ["  software:"] + kv_lines(sw, "    ")
    L += [""] + hosts_lines(data.get("hosts"),
                            "Hardware (every host, from hosts.json):")
    L += network_lines(data, args.network)
    L += ["  Network: one AWS region and subnet; the nodes dial private IPs.", "",
          "4. RAW DATA AND SCRIPTS", "",
          "  raw data (not committed): %s/ -- <label>-c<clients>-t<trial>/ "
          "with every node's .out/.err/.dat/.time, run.json, and (runs through "
          "netbenchmon.py) mon-host<h>.csv and monitor.json; results.csv "
          "(a row a trial), summary.csv, summary.txt; %s, all this report reads "
          "(clientbench.py --report-only, make netbench-data)" % (rel(raw), rel(dpath)),
          "  pbft/bench/remote.mk (make netbench)  runs it and this report",
          "  pbft/bench/clientbench.py             the runs",
          "  pbft/bench/netbenchmon.py             the per-host monitoring (evalmon.py, mon.py)",
          "  pbft/bench/benchplot.py               the plot",
          "  pbft/bench/benchreport.py             this report"]
    L += notes_lines(args.notes)
    (out / "report.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L))

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    for name in ("sweep",):
        s = sub.add_parser(name)
        g = s.add_mutually_exclusive_group(required=True)
        g.add_argument("--data", help="clientbench.py's sweep-data.json")
        g.add_argument("--raw", help="the sweep's raw directory, for its sweep-data.json")
        s.add_argument("--out", required=True)
        s.add_argument("--notes", default="")
        s.add_argument("--appendix", default="",
                       help="text included verbatim after the notes")
        s.add_argument("--network", default="",
                       help="a directory whose network.txt to include when "
                       "RAW and its parent have none")
    args = p.parse_args()
    sweep(args)

if __name__ == "__main__":
    main()
