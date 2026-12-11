#!/usr/bin/env python3

import argparse
import collections
import csv
import datetime
import math
import os
import pathlib
import signal
import statistics
import subprocess
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                os.pardir, os.pardir, "framework", "tools"))
import leanprof

POLL = 0.05
PORT_STRIDE = 100

IMPLS = ("lean",)
SETS = ("short", "long")
WORKLOADS = ("kv", "pay")
MODES = ("serial", "parallel")

Point = collections.namedtuple("Point", [
    "set", "impl", "binary", "workload", "nodes", "load", "pool", "rate",
    "window", "name", "ref_cps", "expected_s"])

RESULT_FIELDS = [
    "run", "set", "impl", "pool", "workload", "nodes", "load", "rate", "offered",
    "capacity", "allotment", "period", "log_window", "window_s", "wall_s",
    "committed", "commit_frac",
    "throughput_cps", "win_throughput_cps",
    "lat_mean_ms", "lat_p50_ms", "lat_p90_ms", "lat_p99_ms",
    "lat_min_ms", "lat_max_ms",
    "cpu_total_s", "cpu_per_commit_ms", "maxrss_mean_kb", "maxrss_max_kb",
    "killed", "failed",
    "ref_cps", "expected_s", "took_s",
    "rate_first_cps", "rate_last_cps", "lat_first_ms", "lat_last_ms",
]

NODE_FIELDS = [
    "run", "set", "impl", "pool", "workload", "nodes", "load", "node",
    "committed", "span_s", "throughput_cps",
    "lat_mean_ms", "lat_p50_ms", "lat_max_ms",
    "cpu_s", "maxrss_kb", "status",
]

def elapsed(seconds):
    minutes, secs = divmod(int(seconds), 60)
    if minutes:
        return "%dm%02ds" % (minutes, secs)
    return "%ds" % secs

def emit(text=""):
    if text:
        sys.stdout.write("[%s] %s\n" % (
            datetime.datetime.now().strftime("%H:%M:%S"), text))
    else:
        sys.stdout.write("\n")
    sys.stdout.flush()

def spawn(argv, out_path, err_path):

    fd_out = os.open(str(out_path), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    fd_err = os.open(str(err_path), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    try:
        return os.posix_spawn(argv[0], argv, os.environ, file_actions=[
            (os.POSIX_SPAWN_DUP2, fd_out, 1),
            (os.POSIX_SPAWN_DUP2, fd_err, 2),
        ])
    finally:
        os.close(fd_out)
        os.close(fd_err)

def resident_kb(pid):
    try:
        with open("/proc/%d/statm" % pid) as f:
            return int(f.read().split()[1]) * PAGE_KB
    except (OSError, ValueError, IndexError):
        return 0

PAGE_KB = os.sysconf("SC_PAGE_SIZE") // 1024

def reap(pids, deadline, max_rss_kb=0):

    done = {}
    killed = set()
    why = ""
    pending = set(pids)
    while pending:
        for pid in list(pending):
            got, status, rusage = os.wait4(pid, os.WNOHANG)
            if got:
                done[pid] = (status, rusage)
                pending.discard(pid)
        if not pending:
            break
        over = time.time() > deadline
        if not over and max_rss_kb and not why:
            held = sum(resident_kb(pid) for pid in pending)
            if held > max_rss_kb:
                why = "held %d MB, over the %d MB limit" % (
                    held // 1024, max_rss_kb // 1024)
                over = True
        if over:
            if not why:
                why = "outlived its window"
            for pid in pending - killed:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                killed.add(pid)
        time.sleep(POLL)
    return done, killed, why

def read_samples(path):
    try:
        text = path.read_text()
    except OSError:
        import gzip
        try:
            with gzip.open(str(path) + ".gz", "rt") as f:
                text = f.read()
        except OSError:
            return []
    pairs = []
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        head, _, tail = line.partition(",")
        try:
            pairs.append((int(head), int(tail)))
        except ValueError:
            continue
    pairs.sort(key=lambda pair: pair[1])
    return pairs

def fifths(pairs):

    if len(pairs) < 10:
        return None
    k = len(pairs) // 5
    first, last = pairs[:k], pairs[-k:]
    t0 = min(start for start, _ in pairs)
    first_span = (first[-1][1] - t0) / 1e6
    last_span = (last[-1][1] - pairs[-k - 1][1]) / 1e6
    return (k / first_span if first_span > 0 else 0.0,
            k / last_span if last_span > 0 else 0.0,
            [(end - start) / 1000.0 for start, end in first],
            [(end - start) / 1000.0 for start, end in last])

def percentile(values, pct):
    rank = max(1, math.ceil(pct / 100.0 * len(values)))
    return values[rank - 1]

def describe(status):
    if os.WIFSIGNALED(status):
        return "signal %d" % os.WTERMSIG(status)
    return "exit %d" % os.WEXITSTATUS(status)

def run_name(impl, workload, nodes, load, pool, long_run=False, repeat=0):
    return "%s-%s-n%d-l%d%s%s%s" % (impl, workload, nodes, load,
                                    "-long" if long_run else "",
                                    "-par" if pool else "",
                                    "-r%d" % (repeat + 1) if repeat else "")

def checkpoints(args, nodes):
    period = args.period if args.period else args.period_per_node * nodes
    window = args.log_window if args.log_window else args.window_per_node * nodes
    return period, window

def run_point(args, point, index):
    impl, binary, workload, nodes, load, pool = point[1:7]
    name, window = point.name, point.window
    outdir = pathlib.Path(args.outdir) / name
    outdir.mkdir(parents=True, exist_ok=True)

    allotment = args.allotment
    capacity = args.capacity if args.capacity else allotment * nodes + 1
    period, log_window = checkpoints(args, nodes)
    port = args.port + index * PORT_STRIDE

    emit("%s: %d nodes, %d operations a node%s, %s, ports %d..%d, about %s"
         % (name, nodes, load,
            " at %g a second" % point.rate
            if workload == "kv" and point.rate else "",
            "a pool of %d threads a node" % pool if pool else "serial",
            port, port + nodes - 1, elapsed(window)))
    if point.expected_s:
        emit("%s: sized from %.0f ops/s, so expected to take about %s"
             % (name, point.ref_cps, elapsed(point.expected_s)))

    keys = outdir / "keys"
    subprocess.run([os.path.abspath(args.keygen), "--num", str(nodes),
                    "--outdir", str(keys)], check=True,
                   stdout=subprocess.DEVNULL)
    common = [
        "--num", str(nodes), "--port", str(port),
        "--pubkeys", str(keys / "pub.json"),
        "--nsamples", str(load), "--timeout", str(window),
        "--cduration", str(args.cduration), "--vduration0", str(args.vduration0),
        "--capacity", str(capacity), "--allotment", str(allotment),
        "--period", str(period), "--window", str(log_window),
        "--outdir", str(outdir),
    ]
    if workload == "pay":
        common.append("--pay")
    elif point.rate:
        common += ["--rate", "%g" % point.rate]
    if pool:
        common += ["--pool", str(pool)]

    if args.profile:
        common.append("--profile")

    started = time.time()
    pids = {}
    for i in range(nodes):
        argv = [os.path.abspath(binary), "--id", str(i),
                "--key", str(keys / ("node%d.key" % i))] + common
        if args.profile and i in args.profile_nodes:
            argv = leanprof.record_argv(outdir / ("node%d.perf.data" % i),
                                        args.profile_freq) + argv
        pids[spawn(argv, outdir / ("node%d.out" % i),
                   outdir / ("node%d.err" % i))] = i
    finished, killed, why = reap(pids, started + window + args.grace,
                                 args.max_rss_mb * 1024)
    wall = time.time() - started

    node_rows = []
    latencies = []
    committed = 0
    throughput = 0.0
    cpu_total = 0.0
    rss = []
    failed = False
    took = 0.0
    rate_first = rate_last = 0.0
    lat_first, lat_last = [], []
    split = point.set == "long"
    for pid, i in sorted(pids.items(), key=lambda kv: kv[1]):
        status, rusage = finished[pid]
        pairs = read_samples(outdir / ("node%d.dat" % i))
        samples = sorted((end - start) / 1000.0 for start, end in pairs)
        first = min((start for start, _ in pairs), default=0)
        last = pairs[-1][1] if pairs else 0
        span = (last - first) / 1e6 if samples and last > first else 0.0
        took = max(took, span)
        parts = fifths(pairs) if split else None
        if parts:
            rate_first += parts[0]
            rate_last += parts[1]
            lat_first.extend(parts[2])
            lat_last.extend(parts[3])
        else:
            split = False
        rate = len(samples) / span if span > 0 else 0.0
        cpu = rusage.ru_utime + rusage.ru_stime
        note = "killed" if pid in killed else describe(status)
        if pid in killed or (os.WIFEXITED(status) and os.WEXITSTATUS(status)):
            failed = True

        committed += len(samples)
        latencies.extend(samples)
        throughput += rate
        cpu_total += cpu
        rss.append(rusage.ru_maxrss)
        node_rows.append({
            "run": name, "set": point.set, "impl": impl, "pool": pool,
            "workload": workload, "nodes": nodes, "load": load, "node": i,
            "committed": len(samples),
            "span_s": "%.3f" % span,
            "throughput_cps": "%.2f" % rate,
            "lat_mean_ms": "%.1f" % statistics.fmean(samples) if samples else "",
            "lat_p50_ms": "%.1f" % percentile(samples, 50) if samples else "",
            "lat_max_ms": "%.1f" % samples[-1] if samples else "",
            "cpu_s": "%.2f" % cpu,
            "maxrss_kb": rusage.ru_maxrss,
            "status": note,
        })

    latencies.sort()
    offered = nodes * load
    result = {
        "run": name, "set": point.set, "impl": impl, "pool": pool,
        "workload": workload, "nodes": nodes, "load": load,
        "rate": point.rate if workload == "kv" and point.rate else "",
        "offered": offered,
        "capacity": capacity, "allotment": allotment,
        "period": period, "log_window": log_window,
        "window_s": window, "wall_s": "%.1f" % wall,
        "committed": committed,
        "commit_frac": "%.3f" % (committed / offered) if offered else "",
        "throughput_cps": "%.2f" % throughput,
        "win_throughput_cps": "%.2f" % (committed / window),
        "lat_mean_ms": "%.1f" % statistics.fmean(latencies) if latencies else "",
        "lat_p50_ms": "%.1f" % percentile(latencies, 50) if latencies else "",
        "lat_p90_ms": "%.1f" % percentile(latencies, 90) if latencies else "",
        "lat_p99_ms": "%.1f" % percentile(latencies, 99) if latencies else "",
        "lat_min_ms": "%.1f" % latencies[0] if latencies else "",
        "lat_max_ms": "%.1f" % latencies[-1] if latencies else "",
        "cpu_total_s": "%.2f" % cpu_total,
        "cpu_per_commit_ms": "%.2f" % (cpu_total * 1000 / committed) if committed else "",
        "maxrss_mean_kb": int(statistics.fmean(rss)) if rss else "",
        "maxrss_max_kb": max(rss) if rss else "",
        "killed": len(killed),
        "failed": int(failed),
        "ref_cps": "%.2f" % point.ref_cps if point.ref_cps else "",
        "expected_s": "%.1f" % point.expected_s if point.expected_s else "",
        "took_s": "%.1f" % took,
        "rate_first_cps": "%.2f" % rate_first if split else "",
        "rate_last_cps": "%.2f" % rate_last if split else "",
        "lat_first_ms": "%.1f" % statistics.fmean(lat_first) if split else "",
        "lat_last_ms": "%.1f" % statistics.fmean(lat_last) if split else "",
    }

    emit("%s: %d/%d committed in %s, %s ops/s, mean %s ms, p99 %s ms%s"
         % (name, committed, offered, elapsed(wall),
            result["throughput_cps"], result["lat_mean_ms"] or "-",
            result["lat_p99_ms"] or "-",
            ", %d NODES KILLED (%s)" % (len(killed), why) if killed else ""))
    if split and point.set == "long":
        emit("%s: took %s; %s ops/s over its first fifth of commits, %s over "
             "its last; mean latency %s ms, then %s ms"
             % (name, elapsed(took), result["rate_first_cps"],
                result["rate_last_cps"], result["lat_first_ms"],
                result["lat_last_ms"]))
    if args.profile:
        _, prow = leanprof.report_run(outdir)
        emit("%s: profile: %s us a step, %s ms of protocol CPU an op, %s allocations an "
             "op%s" % (name, prow.get("us_per_step", "-"),
                       prow.get("proto_cpu_ms_per_op", "-"), prow.get("allocs_per_op", "-"),
                       "; %s" % prow["top_inclusive"] if prow.get("top_inclusive") else ""))
    return result, node_rows

def window_seconds(args, workload, load):

    if workload == "pay":
        return int(math.ceil(args.pay_seconds + args.pay_per * load))
    if args.rate:
        return int(math.ceil(args.kv_seconds + load / args.rate))
    return int(math.ceil(args.kv_seconds + args.kv_per * load))

def matrix(args, binaries):

    points = []
    for workload in args.workloads:
        for nodes in args.nodes:
            for load in args.loads:
                for impl in args.impls:
                    for mode in args.modes:
                        pool = args.pool if mode == "parallel" else 0
                        points.append(Point(
                            "short", impl, binaries[impl], workload, nodes,
                            load, pool,
                            args.rate if workload == "kv" else 0,
                            window_seconds(args, workload, load),
                            run_name(impl, workload, nodes, load, pool),
                            0, 0))
    return points

def reference_row(results, impl, workload, nodes, pool):
    rows = [r for r in results
            if r["set"] == "short" and r["impl"] == impl
            and r["workload"] == workload and r["nodes"] == nodes
            and r["pool"] == pool and not r["failed"]
            and r["committed"] == r["offered"]
            and float(r["throughput_cps"]) > 0]
    if not rows:
        return None
    return max(rows, key=lambda r: r["load"])

def long_points(args, binaries, results):

    points = []
    for workload in args.long_workloads:
        for nodes in args.long_nodes:
            for impl in args.long_impls:
                row = (reference_row(results, impl, workload, nodes, 0)
                       or reference_row(results, impl, workload, nodes,
                                        args.pool))
                ref = (float(row["throughput_cps"]) if row
                       else args.long_rate)
                if workload == "pay":
                    rate = 0
                    load = max(1, int(math.ceil(
                        ref * args.long_seconds / nodes)))
                    expected = load * nodes / ref
                else:
                    rate = round(args.long_kv_frac * ref / nodes, 1)
                    load = max(1, int(math.ceil(rate * args.long_seconds)))
                    expected = load / rate
                for mode in args.long_modes:
                    pool = args.pool if mode == "parallel" else 0
                    for repeat in range(args.long_repeats):
                        points.append(Point(
                            "long", impl, binaries[impl], workload, nodes,
                            load, pool, rate, args.long_window,
                            run_name(impl, workload, nodes, load, pool, True,
                                     repeat),
                            ref, expected))
    return points

def ratio(a, b, fmt="%.2f"):
    try:
        a, b = float(a), float(b)
    except (TypeError, ValueError):
        return "-"
    return fmt % (a / b) if b else "-"

def result_table(rows):
    out = ["  %5s %8s %6s %8s %9s %10s %10s %8s %8s %8s %9s %9s"
           % ("nodes", "K/L", "load", "offered", "committed", "through",
              "win.thr", "mean ms", "p50 ms", "p99 ms", "cpu/op", "maxrss")]
    for r in rows:
        out.append("  %5d %8s %6d %8d %9d %10s %10s %8s %8s %8s %9s %9s"
                   % (r["nodes"], "%d/%d" % (r["period"], r["log_window"]),
                      r["load"], r["offered"],
                      r["committed"], r["throughput_cps"],
                      r["win_throughput_cps"],
                      r["lat_mean_ms"] or "-", r["lat_p50_ms"] or "-",
                      r["lat_p99_ms"] or "-",
                      r["cpu_per_commit_ms"] or "-",
                      "%d MB" % (r["maxrss_max_kb"] // 1024)
                      if r["maxrss_max_kb"] != "" else "-"))
    return out

def compared(rows):
    serial = {r["run"]: r for r in rows if not r["pool"]}
    return [(serial[r["run"].replace("-par", "")], r) for r in rows
            if r["pool"] and r["run"].replace("-par", "") in serial]

def ratio_table(pairs):

    out = ["  %5s %6s %11s %8s %8s %8s %8s %8s"
           % ("nodes", "load", "committed", "through",
              "mean ms", "p99 ms", "cpu/op", "maxrss")]
    for s, p in pairs:
        out.append("  %5d %6d %11s %8s %8s %8s %8s %8s"
                   % (s["nodes"], s["load"],
                      "%d/%d" % (p["committed"], s["committed"]),
                      ratio(p["throughput_cps"], s["throughput_cps"]),
                      ratio(p["lat_mean_ms"], s["lat_mean_ms"]),
                      ratio(p["lat_p99_ms"], s["lat_p99_ms"]),
                      ratio(p["cpu_per_commit_ms"], s["cpu_per_commit_ms"]),
                      ratio(p["maxrss_max_kb"], s["maxrss_max_kb"])))
    return out

def verdict(r):
    if r["failed"]:
        return "FAILED"
    if r["committed"] < r["offered"]:
        return "cut off, %d%% committed" % (100 * r["committed"] // r["offered"])
    if float(r["took_s"]) > 1.25 * float(r["expected_s"]):
        return "slow, %.1fx expected" % (float(r["took_s"]) / float(r["expected_s"]))
    return "as expected"

def long_table(rows, results):
    out = ["  %5s %8s %6s %8s %9s %8s %6s %6s %8s %7s %8s %8s %8s %8s %8s %7s %7s  %s"
           % ("nodes", "K/L", "load", "offered", "committed", "expect", "exp s",
              "took s", "through", "thr/exp", "first", "last",
              "lat 1st", "lat last", "cpu/op", "x short", "maxrss",
              "verdict")]
    for r in rows:
        expect = (float(r["rate"]) * r["nodes"] if r["rate"] != ""
                  else float(r["ref_cps"]))
        short = reference_row(results, r["impl"], r["workload"], r["nodes"],
                              r["pool"])
        out.append("  %5d %8s %6d %8d %9d %8.1f %6s %6s %8s %7s %8s %8s %8s %8s %8s %7s %7s  %s"
                   % (r["nodes"], "%d/%d" % (r["period"], r["log_window"]),
                      r["load"], r["offered"], r["committed"],
                      expect, r["expected_s"], r["took_s"],
                      r["throughput_cps"],
                      ratio(r["throughput_cps"], expect),
                      r["rate_first_cps"] or "-", r["rate_last_cps"] or "-",
                      r["lat_first_ms"] or "-", r["lat_last_ms"] or "-",
                      r["cpu_per_commit_ms"] or "-",
                      ratio(r["cpu_per_commit_ms"], short["cpu_per_commit_ms"])
                      if short else "-",
                      "%d MB" % (r["maxrss_max_kb"] // 1024)
                      if r["maxrss_max_kb"] != "" else "-",
                      verdict(r)))
    return out

def write_summary(args, results, path, cores):
    lines = []
    lines.append("pbft3 local benchmark sweep: load x cluster size")
    lines.append("")
    lines.append("  host          %d cores, all nodes on the loopback interface"
                 % cores)
    lines.append("  built from    %s" % (args.note or "unrecorded"))
    lines.append("  client retry  %d, request timer %d (as the servers read "
                 "--cduration and --vduration0)" % (args.cduration, args.vduration0))
    lines.append("  modes         %s" % ", ".join(
        "parallel, a pool of %d threads a node" % args.pool
        if mode == "parallel" else "serial"
        for mode in dict.fromkeys(args.modes + args.long_modes)))
    lines.append("  open loop     %s" % (
        "%g operations a second a node" % args.rate if args.rate
        else "a node's whole load at once"))
    lines.append("  admission     %s"
                 % ("capacity %d, allotment %d" % (args.capacity, args.allotment)
                    if args.capacity else
                    "allotment %d, capacity = allotment * nodes + 1"
                    % args.allotment))
    lines.append("  checkpoints   %s"
                 % ("period %d, window %d" % checkpoints(args, 0)
                    if args.period and args.log_window else
                    "period %s, window %s (n nodes: %s)"
                    % ("%d" % args.period if args.period
                       else "%d * n" % args.period_per_node,
                       "%d" % args.log_window if args.log_window
                       else "%d * n" % args.window_per_node,
                       ", ".join("n%d %d/%d" % ((n,) + checkpoints(args, n))
                                 for n in sorted(set(args.nodes + args.long_nodes))))))
    lines.append("")
    lines.append("  load is operations offered by each node; offered is all of them.")
    lines.append("  throughput is the aggregate commit rate while the nodes were")
    lines.append("  working, win.through the same commits over the run's window.")
    lines.append("")

    for workload in args.workloads:
        loop = ("closed loop, the payments application" if workload == "pay"
                else "open loop, key-value writes")
        for impl in args.impls:
            mine = [r for r in results
                    if r["set"] == "short" and r["workload"] == workload
                    and r["impl"] == impl]
            for mode in args.modes:
                pooled = mode == "parallel"
                rows = [r for r in mine if bool(r["pool"]) == pooled]
                if rows:
                    lines.append("%s-%s%s -- %s:" % (
                        impl, workload,
                        ", parallel (a pool of %d threads a node)" % args.pool
                        if pooled else "", loop))
                    lines.extend(result_table(rows))
                    lines.append("")
            pairs = compared(mine)
            if pairs:
                lines.append("%s-%s -- parallel / serial, point by point:"
                             % (impl, workload))
                lines.extend(ratio_table(pairs))
                lines.append("")

    longs = [r for r in results if r["set"] == "long"]
    if longs:
        lines.append("long runs, each sized to take about %gs at the rate the "
                     "matrix measured at" % args.long_seconds)
        lines.append("its point (its largest load, same implementation and "
                     "cluster size, serial), or at")
        lines.append("%g ops/s where the matrix has no such run; the closed "
                     "loop offers that many" % args.long_rate)
        lines.append("payments, the open loop %g of that rate, steadily, for "
                     "%gs.  Each has a %ds window."
                     % (args.long_kv_frac, args.long_seconds, args.long_window))
        lines.append("")
        lines.append("  expect is the commit rate the run should keep up, in "
                     "ops/s; first and last")
        lines.append("  are the rates it committed at over its first and its "
                     "last fifth of commits,")
        lines.append("  lat 1st and lat last those operations' mean latencies "
                     "in ms; x short is its")
        lines.append("  CPU an operation over the matrix run at its point in "
                     "its own mode.")
        lines.append("")
    for workload in args.long_workloads:
        loop = ("closed loop, the payments application" if workload == "pay"
                else "open loop, key-value writes at a rate")
        for impl in args.long_impls:
            mine = [r for r in longs
                    if r["workload"] == workload and r["impl"] == impl]
            for mode in args.long_modes:
                pooled = mode == "parallel"
                rows = [r for r in mine if bool(r["pool"]) == pooled]
                if rows:
                    lines.append("%s-%s, long%s -- %s:" % (
                        impl, workload,
                        ", parallel (a pool of %d threads a node)" % args.pool
                        if pooled else "", loop))
                    lines.extend(long_table(rows, results))
                    lines.append("")
            pairs = compared(mine)
            if pairs:
                lines.append("%s-%s, long -- parallel / serial, point by point:"
                             % (impl, workload))
                lines.extend(ratio_table(pairs))
                lines.append("")

    bad = [r for r in results if r["failed"]]
    if bad:
        lines.append("failed runs (a node was killed as hung, or exited nonzero):")
        for r in bad:
            lines.append("  %s: %d killed" % (r["run"], r["killed"]))
        lines.append("")

    text = "\n".join(lines)
    path.write_text(text + "\n")
    return text

def names(words):
    return [piece for word in words for piece in word.replace(",", " ").split()]

def numbers(words):
    return [int(piece) for piece in names(words)]

def main():
    parser = argparse.ArgumentParser(
        description="Sweep the local benchmark over load and cluster size.")
    parser.add_argument("--outdir", default="bench/results/local",
                        help="where the runs and the reports are written")
    parser.add_argument("--lean", help="the Lean server binary")
    parser.add_argument("--keygen",
                        default="../framework/.lake/build/bin/keygen",
                        help="the key generator (the framework's keygen), "
                             "run once a run for its nodes' keys")
    parser.add_argument("--impls", nargs="+", default=list(IMPLS),
                        help="which implementations to run")
    parser.add_argument("--workloads", nargs="+", default=list(WORKLOADS),
                        help="kv (open loop), pay (closed loop), or both")
    parser.add_argument("--loads", nargs="+", default=["2", "4", "8", "16"],
                        help="operations offered by each node")
    parser.add_argument("--nodes", nargs="+", default=["4", "7", "10"],
                        help="cluster sizes")
    parser.add_argument("--modes", nargs="+", default=list(MODES),
                        help="serial (sign and verify on the protocol "
                             "thread), parallel (on a pool), or both")
    parser.add_argument("--pool", type=int, default=os.cpu_count() or 4,
                        help="threads a node signs and verifies on in a "
                             "parallel run")
    parser.add_argument("--port", type=int, default=19000,
                        help="base port; each run takes the next %d" % PORT_STRIDE)
    parser.add_argument("--cduration", type=int, default=1000,
                        help="client retry interval, as the servers' "
                             "--cduration reads it")
    parser.add_argument("--vduration0", type=int, default=100000,
                        help="request timer at epoch 0, as the servers' "
                             "--vduration0 reads it")
    parser.add_argument("--capacity", type=int, default=0,
                        help="pin the admission capacity, else allotment * nodes + 1")
    parser.add_argument("--allotment", type=int, default=16,
                        help="one issuer's share of the capacity: the requests "
                             "a client may have admitted at once")
    parser.add_argument("--period-per-node", type=int, default=32,
                        help="checkpoint period a node (a client) of the "
                             "cluster: the servers' --period is this * nodes")
    parser.add_argument("--window-per-node", type=int, default=64,
                        help="log window a node of the cluster: the servers' "
                             "--window is this * nodes")
    parser.add_argument("--period", type=int, default=0,
                        help="pin the checkpoint period, else scaled with nodes")
    parser.add_argument("--window", dest="log_window", type=int, default=0,
                        help="pin the log window, else scaled with nodes")
    parser.add_argument("--rate", type=float, default=0,
                        help="operations a second each node offers in an "
                             "open-loop run; 0 offers its whole load at once")
    parser.add_argument("--kv-seconds", type=float, default=20,
                        help="fixed part of an open-loop run's window")
    parser.add_argument("--kv-per", type=float, default=0.2,
                        help="seconds an operation added to that window")
    parser.add_argument("--pay-seconds", type=float, default=12,
                        help="fixed part of a closed-loop run's window")
    parser.add_argument("--pay-per", type=float, default=0.8,
                        help="seconds a payment added to that window")
    parser.add_argument("--sets", nargs="+", default=list(SETS),
                        help="short (the matrix), long (runs sized from it), "
                             "or both")
    parser.add_argument("--long-impls", nargs="+", default=None,
                        help="which implementations the long runs run, "
                             "by default --impls")
    parser.add_argument("--long-workloads", nargs="+", default=None,
                        help="which workloads the long runs run, "
                             "by default --workloads")
    parser.add_argument("--long-nodes", nargs="+", default=["4", "10"],
                        help="cluster sizes of the long runs")
    parser.add_argument("--long-modes", nargs="+", default=None,
                        help="modes of the long runs, by default --modes")
    parser.add_argument("--long-repeats", type=int, default=1,
                        help="how many times each long run is made")
    parser.add_argument("--long-seconds", type=float, default=25,
                        help="how long a long run is sized to take")
    parser.add_argument("--long-window", type=int, default=50,
                        help="the window every long run is given, s")
    parser.add_argument("--long-kv-frac", type=float, default=0.5,
                        help="the fraction of the matrix's rate an open-loop "
                             "long run offers")
    parser.add_argument("--long-rate", type=float, default=200,
                        help="ops/s to size a long run at when the matrix did "
                             "not run its point")
    parser.add_argument("--max-rss-mb", type=int, default=0,
                        help="kill a run whose nodes hold more than this "
                             "between them; 0 does not check")
    parser.add_argument("--grace", type=int, default=60,
                        help="seconds past its window a node may take before "
                             "it is killed as hung")
    parser.add_argument("--note", default="",
                        help="what the server was built from, for the summary "
                             "header")
    parser.add_argument("--profile", action="store_true",
                        help="profile every run: the server's --profile on every "
                             "node, and perf on the nodes of --profile-nodes "
                             "(../framework/tools/leanprof.py)")
    parser.add_argument("--profile-nodes", nargs="*", default=["0", "1"],
                        help="the nodes of a run to sample with perf: 0 is the "
                             "leader at epoch 0, 1 a follower")
    parser.add_argument("--profile-freq", type=int, default=499,
                        help="perf's samples a second a thread")
    parser.add_argument("--dry-run", action="store_true",
                        help="print the matrix and what it will cost, run nothing")
    args = parser.parse_args()

    args.impls = names(args.impls)
    args.workloads = names(args.workloads)
    args.loads = numbers(args.loads)
    args.nodes = numbers(args.nodes)
    args.modes = names(args.modes)
    args.sets = names(args.sets)
    args.profile_nodes = numbers(args.profile_nodes)
    if args.profile and args.profile_nodes and not leanprof.perf_binary():
        sys.exit("localbench: --profile samples with perf, and there is no perf "
                 "on the PATH (or say --profile-nodes with no nodes)")
    args.long_impls = names(args.long_impls) if args.long_impls else args.impls
    args.long_workloads = (names(args.long_workloads) if args.long_workloads
                           else args.workloads)
    args.long_nodes = numbers(args.long_nodes)
    args.long_modes = (names(args.long_modes) if args.long_modes
                       else args.modes)
    if "short" not in args.sets:
        args.impls, args.workloads, args.modes = [], [], []
    if "long" not in args.sets:
        args.long_impls, args.long_workloads, args.long_modes = [], [], []

    binaries = {}
    for impl in IMPLS:
        path = getattr(args, impl)
        if impl in args.impls or impl in args.long_impls:
            if not path:
                sys.exit("localbench: --%s is needed to run the %s server"
                         % (impl, impl))
            if not os.access(path, os.X_OK):
                sys.exit("localbench: %s is not an executable binary" % path)
            binaries[impl] = path
    if binaries and not os.access(args.keygen, os.X_OK):
        sys.exit("localbench: --keygen %s is not an executable binary "
                 "(make keygen builds it)" % args.keygen)
    for name in args.sets:
        if name not in SETS:
            sys.exit("localbench: unknown set %r" % name)
    for impl in args.impls + args.long_impls:
        if impl not in IMPLS:
            sys.exit("localbench: unknown implementation %r" % impl)
    for name in args.workloads + args.long_workloads:
        if name not in WORKLOADS:
            sys.exit("localbench: unknown workload %r" % name)
    for name in args.modes + args.long_modes:
        if name not in MODES:
            sys.exit("localbench: unknown mode %r" % name)
    if "parallel" in args.modes + args.long_modes and args.pool < 1:
        sys.exit("localbench: a parallel run needs --pool of at least 1")
    if max(args.nodes + args.long_nodes) > PORT_STRIDE:
        sys.exit("localbench: a cluster of %d wants more than %d ports a run"
                 % (max(args.nodes + args.long_nodes), PORT_STRIDE))
    if args.long_workloads and (args.long_seconds <= 0 or args.long_rate <= 0
                                or args.long_repeats < 1):
        sys.exit("localbench: long runs need positive --long-seconds, "
                 "--long-rate and --long-repeats")
    for n in args.nodes + args.long_nodes:
        period, log_window = checkpoints(args, n)
        if not 0 < period < log_window:
            sys.exit("localbench: period %d, window %d at %d nodes: need "
                     "0 < period < window" % (period, log_window, n))
    if "kv" in args.long_workloads and not 0 < args.long_kv_frac:
        sys.exit("localbench: --long-kv-frac has to be positive")

    points = matrix(args, binaries)
    nlong = (len(args.long_workloads) * len(args.long_nodes)
             * len(args.long_impls) * len(args.long_modes) * args.long_repeats)
    budget = sum(p.window for p in points) + nlong * args.long_window

    if args.dry_run:
        emit("%d runs, about %s of windows:" % (len(points) + nlong,
                                                elapsed(budget)))
        for index, p in enumerate(points):
            emit("  %s: ports %d.., %s"
                 % (p.name, args.port + index * PORT_STRIDE,
                    elapsed(p.window)))
        for index, p in enumerate(long_points(args, binaries, [])):
            emit("  %s: ports %d.., %s, expected to take %s at %g ops/s "
                 "(sized from the matrix when it runs)"
                 % (p.name, args.port + (len(points) + index) * PORT_STRIDE,
                    elapsed(p.window), elapsed(p.expected_s), p.ref_cps))
        return 0

    outdir = pathlib.Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    cores = os.cpu_count() or 0

    if points:
        emit("%d runs over %s nodes x %s operations a node x %s, about %s "
             "of windows" % (len(points), args.nodes, args.loads,
                             " and ".join(args.modes),
                             elapsed(sum(p.window for p in points))))
    if nlong:
        emit("then %d long runs over %s nodes, each about %gs in a %ds window"
             % (nlong, args.long_nodes, args.long_seconds, args.long_window))

    results = []
    started = time.time()
    with open(outdir / "results.csv", "w", newline="") as rf, \
            open(outdir / "by-node.csv", "w", newline="") as nf:
        result_csv = csv.DictWriter(rf, RESULT_FIELDS)
        node_csv = csv.DictWriter(nf, NODE_FIELDS)
        result_csv.writeheader()
        node_csv.writeheader()
        def sweep(todo, first):
            for index, point in enumerate(todo, first):
                emit()
                result, node_rows = run_point(args, point, index)
                results.append(result)
                result_csv.writerow(result)
                node_csv.writerows(node_rows)
                rf.flush()
                nf.flush()

        sweep(points, 0)
        longs = long_points(args, binaries, results)
        sweep(longs, len(points))

    emit()
    print(write_summary(args, results, outdir / "summary.txt", cores))
    if args.profile:
        leanprof.report_sweep(outdir)
        emit("profiles in %s and each run's profile.txt"
             % (outdir / "profile.txt"))
    emit("swept %d runs in %s; results in %s"
         % (len(results), elapsed(time.time() - started), outdir))
    return 1 if any(r["failed"] for r in results) else 0

if __name__ == "__main__":
    sys.exit(main())
