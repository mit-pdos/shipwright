#!/usr/bin/env python3

'Run the server as a replicated service with separate clients, on the hosts'

import argparse
import csv
import datetime
import json
import math
import os
import pathlib
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import netbench as nb
import perfcalib
from localbench import elapsed, emit, percentile, read_samples

REMOTE = nb.REMOTE
PAY_NSAMPLES = 100 * 1000 * 1000
NOFILE = 65536

RESULT_FIELDS = [
    "label", "run", "trial", "replicas", "clients", "pool", "seconds",
    "window_s", "ops_window", "throughput_ops", "lat_mean_ms", "lat_p50_ms",
    "lat_p75_ms", "lat_p90_ms", "lat_p99_ms", "lat_p999_ms", "lat_min_ms",
    "lat_max_ms", "ops_total",
    "rate_first_third", "rate_last_third", "steady",
    "replica_cpu_s", "replica_cpu_us_per_op", "replica_maxrss_kb",
    "clients_reporting", "failed", "note",
]
SUMMARY_FIELDS = [
    "label", "replicas", "clients", "trials", "tput_median", "tput_min",
    "tput_max", "lat_median_ms", "lat_min_ms", "lat_max_ms",
    "p99_median_ms", "cpu_us_per_op_median",
]

WINDOW_FLAG_HELP = b"payments the closed loop keeps outstanding"

RECEIVED = re.compile(r"^item received (\d+) @ (\S+)", re.MULTILINE)

def run_name(label, clients, trial):
    return "%s-c%d-t%d" % (label, clients, trial)

def read_text(path):
    import gzip
    try:
        return path.read_text(errors="replace")
    except OSError:
        pass
    try:
        with gzip.open(str(path) + ".gz", "rt", errors="replace") as f:
            return f.read()
    except OSError:
        return None

def client_ops(outdir, node):
    dat = outdir / ("node%d.dat" % node)
    if not dat.exists() and not pathlib.Path(str(dat) + ".gz").exists():
        return None
    pairs = read_samples(dat)
    if not pairs:
        return []
    text = read_text(outdir / ("node%d.out" % node))
    if text is None:
        return None
    last = None
    for m in RECEIVED.finditer(text):
        last = m
    if last is None:
        return None
    anchor = nb.wall_us(last.group(2))
    end_last = max(end for _, end in pairs)
    return [(anchor + (end - end_last), (end - start) / 1000.0)
            for start, end in pairs]

def measure(args, outdir, replicas, clients, seconds):
    per = {}
    for j in range(clients):
        ops = client_ops(outdir, replicas + j)
        if ops:
            per[j] = sorted(ops)
    row = {"clients_reporting": len(per)}
    if not per:
        return row
    t0 = statistics.median(ops[0][0] for ops in per.values())
    t1 = t0 + seconds * 1e6
    lo = t0 + args.ramp_up * 1e6
    hi = t1 - args.ramp_down * 1e6
    total = sum(len(ops) for ops in per.values())
    row["ops_total"] = total
    if hi <= lo:
        row["note"] = "window empty (t1 - t0 = %.1f s)" % ((t1 - t0) / 1e6)
        return row
    lats = sorted(l for ops in per.values() for t, l in ops if lo <= t < hi)
    win = (hi - lo) / 1e6
    third = (hi - lo) / 3
    n1 = sum(1 for ops in per.values() for t, _ in ops if lo <= t < lo + third)
    n3 = sum(1 for ops in per.values() for t, _ in ops if hi - third <= t < hi)
    row["rate_first_third"] = "%.1f" % (n1 / (third / 1e6))
    row["rate_last_third"] = "%.1f" % (n3 / (third / 1e6))
    row["steady"] = int(n1 > 0 and n3 >= 0.9 * n1)
    row.update({
        "window_s": "%.1f" % win, "ops_window": len(lats),
        "throughput_ops": "%.1f" % (len(lats) / win),
    })
    if lats:
        row.update({
            "lat_mean_ms": "%.2f" % statistics.fmean(lats),
            "lat_p50_ms": "%.2f" % percentile(lats, 50),
            "lat_p75_ms": "%.2f" % percentile(lats, 75),
            "lat_p90_ms": "%.2f" % percentile(lats, 90),
            "lat_p99_ms": "%.2f" % percentile(lats, 99),
            "lat_p999_ms": "%.2f" % percentile(lats, 99.9),
            "lat_min_ms": "%.2f" % lats[0], "lat_max_ms": "%.2f" % lats[-1],
        })
    cpu, rss = 0.0, []
    for i in range(replicas):
        t = nb.parse_time(outdir / ("node%d.time" % i))
        if t is None:
            cpu = None
            break
        cpu += t[0]
        rss.append(t[1])
    if cpu is not None:
        row["replica_cpu_s"] = "%.1f" % cpu
        row["replica_cpu_us_per_op"] = "%.1f" % (cpu * 1e6 / total) if total else ""
        row["replica_maxrss_kb"] = max(rss)
    return row

def run_one(args, hosts, info, clients, trial, index):
    R = args.replicas
    H = len(args.client_host_ids)
    n = R + clients
    name = run_name(args.label, clients, trial)
    outdir = pathlib.Path(args.outdir) / name
    shutil.rmtree(outdir, ignore_errors=True)
    outdir.mkdir(parents=True)
    host_of = list(range(R)) + [args.client_host_ids[j % H]
                                for j in range(clients)]
    port = args.port + (index % 4) * 1000
    book = ["%s:%d" % (hosts.entry(host_of[i])["private_ip"], port + i)
            for i in range(n)]
    (outdir / "addrbook.json").write_text(json.dumps(book, indent=1) + "\n")
    keys = outdir / "keys"
    subprocess.run([args.keygen, "--num", str(n), "--outdir", str(keys)],
                   check=True, stdout=subprocess.DEVNULL)
    pub = (keys / "pub.json").read_bytes()
    rsa_tar = None
    if args.unsafe_2014_keys != "none":
        import bftsmart2014keys
        bftsmart2014keys.generate(outdir / "rsa", n, R,
                                  args.unsafe_2014_keys == "rsa")
        rsa_tar = subprocess.run(["tar", "cf", "-", "-C", str(outdir), "rsa"],
                                 stdout=subprocess.PIPE, check=True).stdout
    used = sorted(set(host_of))
    nodes_on = {h: [i for i in range(n) if host_of[i] == h] for h in used}
    rdir = "%s/runs/%s" % (REMOTE, name)
    home = "%s/b-%s" % (REMOTE, args.digest)
    capacity = args.capacity or args.allotment * n + 1
    period = args.period or args.period_per_node * R
    window = args.log_window or args.window_per_node * R

    emit("%s: %d replicas, %d clients on %d hosts, ports %d.., %s"
         % (name, R, clients, H, port, elapsed(args.seconds)))

    def provision(h):
        hosts.run(h, "rm -rf %s/runs; mkdir -p %s/keys && cat > %s/addrbook.json"
                     % (REMOTE, rdir, rdir), stdin=json.dumps(book).encode())
        hosts.run(h, "cat > %s/keys/pub.json" % rdir, stdin=pub)
        tar = subprocess.run(
            ["tar", "cf", "-", "-C", str(keys)] +
            ["node%d.key" % i for i in nodes_on[h]],
            stdout=subprocess.PIPE, check=True).stdout
        hosts.run(h, "umask 077 && tar xf - -C %s/keys" % rdir, stdin=tar)
        if rsa_tar is not None:
            hosts.run(h, "umask 077 && tar xf - -C %s" % rdir, stdin=rsa_tar)
    hosts.each(used, provision)

    flags = [
        "--num", str(n), "--clients", str(clients),
        "--addrbook", "addrbook.json", "--pubkeys", "keys/pub.json",
        "--timeout", str(args.seconds),
        "--cduration", str(args.cduration), "--vduration0", str(args.vduration0),
        "--capacity", str(capacity), "--allotment", str(args.allotment),
        "--period", str(period), "--window", str(window),
        "--outdir", ".", "--nsamples", str(PAY_NSAMPLES),
    ] + (["--pay"] if args.app == "pay" else
         ["--null", "--req-size", str(args.req_size),
          "--rep-size", str(args.rep_size)]) + args.node_flags.split()
    exe = "$HOME/%s/lib/%s --library-path $HOME/%s/lib $HOME/%s/server" % (
        home, args.loader, home, home)
    limit = args.seconds + args.grace

    def node_cmd(i, pool, timed):
        f = flags + (["--pool", str(pool)] if pool else [])
        if i < R:
            f = f + args.replica_flags.split()
        else:
            f = f + client_flags
        t = "/usr/bin/time -f '%%e %%U %%S %%M' -o node%d.time " % i if timed else ""
        return ("timeout -s KILL %d %s%s --id %d --key keys/node%d.key %s "
                "> node%d.out 2> node%d.err"
                % (limit, t, exe, i, i, " ".join(shlex.quote(x) for x in f),
                   i, i))

    env = list(args.remote_env or [])
    side = pathlib.Path(args.server).parent / "env" / pathlib.Path(args.server).name
    if not env and side.is_file():
        env = [l.strip() for l in side.read_text().splitlines() if l.strip()]
    remote_env = "".join("export %s; " % shlex.quote(e) for e in env)
    if env:
        print("remote environment: %s" % " ".join(env))
    client_flags = args.client_flags
    if client_flags:
        print("client flags: %s" % " ".join(client_flags))

    perf_hosts = [h for h in (args.perf_hosts or []) if h < R]
    for h in perf_hosts:
        hosts.run(h, perfcalib.perf_start_cmd(name, h, args.perf_delay,
                                              args.perf_seconds, args.perf_freq))

    procs = {}
    started = time.time()

    def launch(h):
        if h < R:
            body = "exec " + node_cmd(h, args.pool, info[h]["has_time"])
        else:
            body = " ".join("%s & " % node_cmd(i, args.client_pool, False)
                            for i in nodes_on[h]) + "wait"
        command = ("cd %s && ulimit -n %d 2>/dev/null || ulimit -n $(ulimit -Hn); "
                   "echo $$ > host.pid; %s%s" % (rdir, NOFILE, remote_env, body))
        if len(command) > 100000:
            hosts.run(h, "cat > %s/launch.sh" % rdir, stdin=command.encode())
            command = "setsid bash %s/launch.sh" % rdir
        else:
            command = "setsid bash -c %s" % shlex.quote(command)
        log = open(outdir / ("ssh-host%d.log" % h), "wb")
        procs[h] = (subprocess.Popen(hosts.ssh_argv(h, command),
                                     stdin=subprocess.DEVNULL, stdout=log,
                                     stderr=subprocess.STDOUT), log)

    if getattr(args, "clients_first", False):
        for h in used:
            if h >= R:
                launch(h)
        wait_until = time.time() + 120
        pending = {h for h in used if h >= R}
        while pending and time.time() < wait_until:
            for h in sorted(pending):
                out = hosts.run(h, "cat %s/node*.out 2>/dev/null | grep -c "
                                   "'listening for TCP' || true" % rdir, check=False)
                if out.strip().isdigit() and int(out) >= len(nodes_on[h]):
                    pending.discard(h)
            if pending:
                time.sleep(0.5)
        time.sleep(args.client_delay)
        for h in range(R):
            launch(h)
    else:
        for h in range(R):
            launch(h)
        wait_until = time.time() + 120
        pending = set(range(R))
        while pending and time.time() < wait_until:
            for h in sorted(pending):
                out = hosts.run(h, "grep -c 'listening for TCP' %s/node%d.out "
                                   "2>/dev/null || true" % (rdir, h), check=False)
                if out.strip() not in ("", "0"):
                    pending.discard(h)
            if pending:
                time.sleep(0.5)
        time.sleep(args.client_delay)
        for h in used:
            if h >= R:
                launch(h)
    deadline = started + limit + 60
    codes, killed = {}, set()
    while len(codes) < len(procs):
        for h, (p, log) in procs.items():
            if h not in codes and p.poll() is not None:
                codes[h] = p.returncode
                log.close()
        if time.time() > deadline:
            for h, (p, log) in procs.items():
                if h not in codes:
                    p.kill()
                    codes[h] = p.wait()
                    killed.add(h)
                    log.close()
            break
        time.sleep(1)
    wall = time.time() - started
    kill_all(hosts, used)

    def fetch(h):
        if getattr(args, "fetch_trim", False):
            hosts.run(h, "cd %s && for f in node*.out; do grep -E 'item received|"
                         "event |exiting|listening|PANIC|panic|error|note:|stable|fetch|checkpoint|PERSIST|RSARING|LAZYMAC|POOLRING' \"$f\" > \"$f.t\"; "
                         "mv \"$f.t\" \"$f\"; done; true" % rdir, check=False, timeout=600)
        data = hosts.run(h, "cd %s && tar czf - node*.out node*.err node*.dat "
                            "node*.time node*.prof heap*.prof alloc*.prof "
                            "2>/dev/null" % rdir,
                         check=False, binary=True, timeout=600)
        if data:
            subprocess.run(["tar", "xzf", "-", "-C", str(outdir)], input=data,
                           stderr=subprocess.DEVNULL)
    hosts.each(used, fetch)

    def fetch_perf(h):
        log = hosts.run(h, perfcalib.perf_wait_cmd(name), check=False)
        (outdir / ("perf-host%d.log" % h)).write_text(log)
        exe = [l[4:] for l in log.splitlines() if l.startswith("exe=")]
        (outdir / ("perf-host%d.exe" % h)).write_text((exe[-1] if exe else "") + "\n")
        data = hosts.run(h, perfcalib.perf_fetch_cmd(name), check=False,
                         binary=True, timeout=1800)
        if data:
            (outdir / ("perf-host%d.data.gz" % h)).write_bytes(data)
        hosts.run(h, perfcalib.perf_clean_cmd(name), check=False)
    if perf_hosts:
        hosts.each(perf_hosts, fetch_perf)
    if not args.keep_remote:
        hosts.each(used, lambda h: hosts.run(h, "rm -rf %s" % rdir, check=False))
    shutil.rmtree(keys, ignore_errors=True)
    shutil.rmtree(outdir / "rsa", ignore_errors=True)
    run = {"label": args.label, "run": name, "trial": trial, "replicas": R,
           "clients": clients, "pool": args.pool, "seconds": args.seconds,
           "wall_s": round(wall, 1), "host_of": host_of, "port": port,
           "capacity": capacity, "period": period, "window": window,
           "ramp_up": args.ramp_up, "ramp_down": args.ramp_down,
           "client_flags": client_flags,
           "host_exit": {str(h): codes.get(h) for h in used},
           "killed": sorted(killed)}
    (outdir / "run.json").write_text(json.dumps(run, indent=1) + "\n")
    row = row_of(args, outdir, run)
    emit("%s: %s ops/s (first third %s, last %s), mean %s ms, p99 %s ms, "
         "replica CPU %s us/op%s"
         % (name, row.get("throughput_ops", "-"), row.get("rate_first_third", "-"),
            row.get("rate_last_third", "-"), row.get("lat_mean_ms", "-"),
            row.get("lat_p99_ms", "-"), row.get("replica_cpu_us_per_op", "-"),
            " FAILED: " + row["note"] if row["failed"] else ""))
    return row

def row_of(args, outdir, run):
    R, C = run["replicas"], run["clients"]
    row = {k: run[k] for k in ("label", "run", "trial", "replicas", "clients",
                               "pool", "seconds")}
    row.update(measure(args, outdir, R, C, run["seconds"]))
    notes = [row.get("note", "")] if row.get("note") else []
    failed = bool(run["killed"])
    if run["killed"]:
        notes.append("killed on hosts %s" % run["killed"])
    for i in range(R + C):
        out = outdir / ("node%d.out" % i)
        err = outdir / ("node%d.err" % i)
        e = read_text(err) or ""
        if "PANIC" in e or "uncaught exception" in e or "INTERNAL PANIC" in e:
            failed = True
            notes.append("node%d: %s" % (i, e.strip().splitlines()[-1][:120]))
        if not out.exists() and not pathlib.Path(str(out) + ".gz").exists():
            failed = True
            notes.append("node%d: no output" % i)
    if row["clients_reporting"] < C:
        notes.append("%d of %d clients reported" % (row["clients_reporting"], C))
        failed = failed or row["clients_reporting"] == 0
    row["failed"] = int(failed)
    row["note"] = "; ".join(notes)[:400]
    return row

def kill_all(hosts, which):
    hosts.each(which, lambda h: hosts.run(
        h, "for p in %s/runs/*/host.pid; do [ -f \"$p\" ] && "
           "kill -9 -- -$(cat \"$p\") 2>/dev/null; done; "
           "pkill -9 -f '%s/b-.*/server' ; true" % (REMOTE, REMOTE),
        check=False))

def summarize(rows):
    points = {}
    for r in rows:
        if int(r.get("failed") or 0) or not r.get("throughput_ops"):
            continue
        points.setdefault((r["label"], int(r["replicas"]), int(r["clients"])),
                          []).append(r)
    out = []
    for (label, R, C), rs in sorted(points.items()):
        tp = [float(r["throughput_ops"]) for r in rs]
        lat = [float(r["lat_mean_ms"]) for r in rs if r.get("lat_mean_ms")]
        p99 = [float(r["lat_p99_ms"]) for r in rs if r.get("lat_p99_ms")]
        cpu = [float(r["replica_cpu_us_per_op"]) for r in rs
               if r.get("replica_cpu_us_per_op")]
        out.append({
            "label": label, "replicas": R, "clients": C, "trials": len(rs),
            "tput_median": "%.1f" % statistics.median(tp),
            "tput_min": "%.1f" % min(tp), "tput_max": "%.1f" % max(tp),
            "lat_median_ms": "%.2f" % statistics.median(lat) if lat else "",
            "lat_min_ms": "%.2f" % min(lat) if lat else "",
            "lat_max_ms": "%.2f" % max(lat) if lat else "",
            "p99_median_ms": "%.2f" % statistics.median(p99) if p99 else "",
            "cpu_us_per_op_median": "%.1f" % statistics.median(cpu) if cpu else "",
        })
    return out

def _jload(path):
    try:
        return json.loads(pathlib.Path(path).read_text())
    except (OSError, ValueError):
        return None

def _network(outdir):
    for d in (outdir, outdir.parent):
        f = d / "network.txt"
        if f.exists():
            pairs = d / "netpairs.txt"
            last = pairs.read_text().rstrip().splitlines()[-1:] if pairs.exists() else None
            return {"dir": str(d.resolve()), "text": f.read_text(),
                    "pairs": (last[0] if last else "") if last is not None else None}
    return None

def write_data(args, outdir):
    import hashlib
    import sweepdata
    old = sweepdata.load(outdir) or {}
    ramps = {"ramp_up": args.ramp_up, "ramp_down": args.ramp_down}
    same_ramps = all(old.get(k) == v for k, v in ramps.items())
    cached = {r["run"]: r for r in old.get("runs", [])} if same_ramps else {}
    runs, measured = {}, 0
    for rj in sorted(outdir.glob("*/run.json")):
        b = rj.read_bytes()
        sha = hashlib.sha256(b).hexdigest()
        c = cached.get(rj.parent.name)
        if c and c["run_json_sha256"] == sha:
            row = c["row"]
        else:
            row = row_of(args, rj.parent, json.loads(b))
            measured += 1
        mon = _jload(rj.parent / "monitor.json")
        if mon is not None:
            mon = {k: v for k, v in mon.items() if k != "per_second_from_tc"}
        elif c:
            mon = c.get("monitor")
        runs[rj.parent.name] = {"run": rj.parent.name, "run_json_sha256": sha,
                                "row": row, "monitor": mon}
    kept = [r for n, r in cached.items() if n not in runs]
    for r in kept:
        runs[r["run"]] = r
    cfg = None
    for p in sorted(outdir.glob("config-*.json")):
        cfg = _jload(p) or cfg
    data = dict({"version": sweepdata.DATA_VERSION, "raw": str(outdir.resolve()),
                 "fields": RESULT_FIELDS, "config": cfg,
                 "build": _jload(outdir / "build.json"),
                 "software": _jload(outdir / "software.json"),
                 "hosts": _jload(outdir / "hosts.json"),
                 "network": _network(outdir),
                 "runs": [runs[n] for n in sorted(runs)]}, **ramps)
    tmp = sweepdata.path_of(outdir).with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=1) + "\n")
    tmp.replace(sweepdata.path_of(outdir))
    print("clientbench: %s: %d runs (%d measured from raw files, %d kept without "
          "their directories)" % (sweepdata.path_of(outdir), len(runs), measured,
                                  len(kept)),
          file=sys.stderr if getattr(args, "report_only", False) else sys.stdout)
    return [r["row"] for r in data["runs"]]

def write_report(args):
    outdir = pathlib.Path(args.outdir)
    rows = write_data(args, outdir)
    rows.sort(key=lambda r: (r["label"], int(r["clients"]), int(r["trial"])))
    with open(outdir / "results.csv", "w", newline="") as f:
        w = csv.DictWriter(f, RESULT_FIELDS, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    summ = summarize(rows)
    with open(outdir / "summary.csv", "w", newline="") as f:
        w = csv.DictWriter(f, SUMMARY_FIELDS)
        w.writeheader()
        w.writerows(summ)
    L = ["clientbench: %s" % outdir, ""]
    L.append("%-10s %4s %6s %3s  %22s  %24s  %8s  %8s" % (
        "label", "R", "C", "n", "throughput ops/s med [min,max]",
        "mean lat ms med [min,max]", "p99 ms", "cpu us/op"))
    for s in summ:
        L.append("%-10s %4d %6d %3d  %8s [%s, %s]  %8s [%s, %s]  %8s  %8s" % (
            s["label"], s["replicas"], s["clients"], s["trials"],
            s["tput_median"], s["tput_min"], s["tput_max"],
            s["lat_median_ms"], s["lat_min_ms"], s["lat_max_ms"],
            s["p99_median_ms"], s["cpu_us_per_op_median"]))
    bad = [r for r in rows if int(r["failed"])]
    if bad:
        L += ["", "failed runs (left out of the summary):"]
        L += ["  %s: %s" % (r["run"], r["note"]) for r in bad]
    (outdir / "summary.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L))
    return rows

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--outdir", default="bench/clients")
    p.add_argument("--label", default="lean")
    p.add_argument("--server", default=".lake/build/bin/server")
    p.add_argument("--keygen", default="../framework/.lake/build/bin/keygen")
    p.add_argument("--addrbook", default="../addrbook.json")
    p.add_argument("--ssh-key", default=os.environ.get("NB_SSH_KEY") or os.path.expanduser("~/.ssh/consensus-key.pem"))
    p.add_argument("--ssh-user", default=os.environ.get("NB_SSH_USER") or "ec2-user")
    p.add_argument("--replicas", type=int, default=7)
    p.add_argument("--client-hosts", type=int, default=0,
                   help="hosts after the replicas' that run clients "
                   "(0: every host left)")
    p.add_argument("--clients", nargs="+", type=int, default=[16])
    p.add_argument("--trials", type=int, default=5)
    p.add_argument("--seconds", type=int, default=300)
    p.add_argument("--ramp-up", type=float, default=15)
    p.add_argument("--ramp-down", type=float, default=15)
    p.add_argument("--cooldown", type=int, default=10)
    p.add_argument("--pool", type=int, default=0)
    p.add_argument("--client-pool", type=int, default=0)
    p.add_argument("--port", type=int, default=19000)
    p.add_argument("--cduration", type=int, default=1000)
    p.add_argument("--vduration0", type=int, default=100000)
    p.add_argument("--allotment", type=int, default=None,
                   help="default 16, or 1.5 x the client window if that is "
                   "more")
    p.add_argument("--capacity", type=int, default=0)
    p.add_argument("--remote-env", action="append", metavar="VAR=VALUE",
                   help="set in every remote process's environment (repeatable)")
    p.add_argument("--period-per-node", type=int, default=32)
    p.add_argument("--window-per-node", type=int, default=64)
    p.add_argument("--period", type=int, default=0)
    p.add_argument("--window", dest="log_window", type=int, default=0)
    p.add_argument("--grace", type=int, default=60)
    p.add_argument("--client-delay", type=float, default=2.0,
                   help="seconds between every replica listening and the "
                   "clients starting")
    p.add_argument("--replica-flags", default="",
                   help="more server flags for the replicas (e.g. --profile)")
    p.add_argument("--client-window", type=int, default=1, metavar="W",
                   help="payments each client keeps outstanding (the server's "
                   "--outstanding, passed to the clients only when W > 1; "
                   "default 1, the closed loop of one)")
    p.add_argument("--app", choices=["pay", "null"], default="pay",
                   help="the closed loop's application: payments (default) or "
                   "BFTSMART-COMPARE's null application (--req-size, "
                   "--rep-size bytes)")
    p.add_argument("--req-size", type=int, default=0)
    p.add_argument("--rep-size", type=int, default=0)
    p.add_argument("--unsafe-2014-keys", choices=["none", "macs", "rsa"],
                   default="none",
                   help="BFTSMART-COMPARE: make and send --unsafe-macs' "
                   "BFT-SMaRt 2014 keys (bftsmart2014keys.py) to every "
                   "host's run directory as rsa/; 'rsa' also every client's "
                   "RSA-1024 key (--unsafe-rsa-requests)")
    p.add_argument("--node-flags", default="",
                   help="more server flags for every node (e.g. --macs "
                   "--sparse-clients)")
    p.add_argument("--keep-remote", action="store_true")
    p.add_argument("--append", action="store_true",
                   help="keep the runs already in --outdir and skip those done")
    p.add_argument("--report-only", action="store_true")
    p.add_argument("--perf-hosts", type=int, nargs="*", default=[],
                   help="replica hosts to profile (perf record -g) in every "
                   "run; perf-host<h>.data.gz etc. in the run's directory")
    p.add_argument("--perf-delay", type=float, default=40,
                   help="seconds after the replica's process appears")
    p.add_argument("--perf-seconds", type=float, default=30)
    p.add_argument("--perf-freq", type=int, default=999)
    p.add_argument("--dry-run", action="store_true")
    args = p.parse_args()
    side = pathlib.Path(args.server).parent / "args" / pathlib.Path(args.server).name
    if side.is_file():
        extra = []
        for line in side.read_text().splitlines():
            extra += line.split("#", 1)[0].split()
        if extra:
            print("clientbench: sidecar arguments %s" % " ".join(extra))
            args = p.parse_args(sys.argv[1:] + extra)
    if args.report_only:
        write_report(args)
        return 0
    try:
        book = json.loads(pathlib.Path(args.addrbook).read_text())
    except OSError:
        if not args.dry_run:
            raise
        book = [{"private_ip": "10.0.0.%d" % (i + 1)} for i in range(16)]
    R = args.replicas
    if R < 4 or R % 3 != 1:
        sys.exit("clientbench: %d replicas is not 3f+1" % R)
    H = args.client_hosts or len(book) - R
    if H < 1 or R + H > len(book):
        sys.exit("clientbench: %d replicas and %d client hosts, but %s lists "
                 "%d hosts" % (R, H, args.addrbook, len(book)))
    args.client_host_ids = list(range(R, R + H))
    if args.client_window < 1:
        sys.exit("clientbench: --client-window %d is not at least 1"
                 % args.client_window)
    args.client_flags = []
    if args.client_window > 1:
        try:
            exe = pathlib.Path(args.server).read_bytes()
        except OSError:
            exe = None
        if exe is not None and WINDOW_FLAG_HELP not in exe:
            sys.exit("clientbench: --client-window %d, but %s has no "
                     "--outstanding flag (build it with the window commit)"
                     % (args.client_window, args.server))
        del exe
        args.client_flags += ["--outstanding", str(args.client_window)]
    side = (pathlib.Path(args.server).parent / "flags"
            / pathlib.Path(args.server).name)
    if side.is_file():
        args.client_flags += [w for l in side.read_text().splitlines()
                              for w in l.split("#", 1)[0].split()]
    window = args.client_window
    for k, w in enumerate(args.client_flags[:-1]):
        if w in ("--outstanding", "-outstanding") and \
                args.client_flags[k + 1].isdigit():
            window = int(args.client_flags[k + 1])
    args.effective_window = window
    if args.allotment is None:
        args.allotment = max(16, window + (window + 1) // 2)
    if window > 1:
        emit("clientbench: %d outstanding a client, allotment %d"
             % (window, args.allotment))
    if window >= args.allotment:
        emit("clientbench: warning: %d outstanding a client >= --allotment "
             "%d: the primary drops some requests, which wait for the resend"
             % (window, args.allotment))
    points = [(t, c) for t in range(1, args.trials + 1) for c in args.clients]
    emit("%d runs of %d s (%d replicas, clients %s on %d hosts), about %s"
         % (len(points), args.seconds, R, args.clients, H,
            elapsed(len(points) * (args.seconds + args.cooldown + 40))))
    if args.dry_run:
        for t, c in points:
            emit("  " + run_name(args.label, c, t))
            for h in args.perf_hosts:
                emit("    host %d before the run: %s" % (h, perfcalib.perf_start_cmd(
                    run_name(args.label, c, t), h, args.perf_delay,
                    args.perf_seconds, args.perf_freq)))
                emit("    host %d after the run:  %s; %s > perf-host%d.data.gz; %s"
                     % (h, perfcalib.perf_wait_cmd(run_name(args.label, c, t)),
                        perfcalib.perf_fetch_cmd(run_name(args.label, c, t)), h,
                        perfcalib.perf_clean_cmd(run_name(args.label, c, t))))
        if args.perf_hosts:
            emit("  perf on hosts %s first: %s" % (args.perf_hosts, perfcalib.PERF_PREP))
        return 0
    args.keygen = os.path.abspath(args.keygen)
    outdir = pathlib.Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    hosts = nb.Hosts(args, book)
    which = list(range(R + H))
    try:
        info = hosts.each(which, lambda i: nb.probe(hosts, i))
        tasks_limits(args, hosts, R, H)
        for h in args.perf_hosts:
            prep = hosts.run(h, perfcalib.PERF_PREP).strip()
            emit("  host %d: %s" % (h, prep))
            if "perf= " in prep + " ":
                sys.exit("clientbench: host %d has no perf (dnf install perf)" % h)
        (outdir / "hosts.json").write_text(json.dumps(info, indent=1) + "\n")
        for h in info:
            emit("  host %d: %s, %d cores, %s MB, %s" % (
                h["host"], h.get("instance_type") or "?", h["cores"],
                h.get("mem_mb"), h.get("cpu")))
        digest, loader, libs, tgz = nb.bundle(args, outdir / "bundle")
        args.digest, args.loader = digest, loader
        sw = nb.software(args, digest, libs, loader)
        (outdir / "software.json").write_text(json.dumps(sw, indent=1) + "\n")
        nb.cleanup(hosts, which)
        kill_all(hosts, which)
        nb.deploy(hosts, which, digest, loader, tgz)
        shutil.rmtree(outdir / "bundle", ignore_errors=True)
        tgz.unlink()
        cfg = {k: v for k, v in vars(args).items()
               if isinstance(v, (int, float, str, list)) and k != "ssh_key"}
        cfg["started"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        (outdir / ("config-%s.json" % args.label)).write_text(
            json.dumps(cfg, indent=1) + "\n")
        started = time.time()
        for index, (t, c) in enumerate(points):
            name = run_name(args.label, c, t)
            if args.append and (outdir / name / "run.json").exists():
                continue
            emit("run %d of %d, %s elapsed" % (index + 1, len(points),
                                               elapsed(time.time() - started)))
            run_one(args, hosts, info, c, t, index)
            write_report_quiet(args)
            time.sleep(args.cooldown)
    finally:
        hosts.close()
    write_report(args)
    return 0

TASKS = r"""
s=user-$(id -u).slice
cur=$(systemctl show "$s" -p TasksMax --value 2>/dev/null)
if [ -n "$cur" ] && [ "$cur" != infinity ]; then
  sudo -n systemctl set-property --runtime "$s" TasksMax=infinity >/dev/null 2>&1 || true
fi
echo "tasksmax=$(systemctl show "$s" -p TasksMax --value 2>/dev/null)"
echo "threadsmax=$(cat /proc/sys/kernel/threads-max)"
"""

def tasks_limits(args, hosts, R, H):
    C = max(args.clients)
    per_host = -(-C // H)
    sparse = "--sparse-clients" in args.node_flags.split()
    need = per_host * (R + (0 if sparse else C) + 16)
    for h in args.client_host_ids:
        vals = dict(l.partition("=")[::2] for l in
                    hosts.run(h, TASKS).splitlines() if "=" in l)
        for key in ("tasksmax", "threadsmax"):
            v = vals.get(key, "").strip()
            if v.isdigit() and need > int(v):
                sys.exit("clientbench: host %d: %d clients need about %d "
                         "threads a client host, over its %s of %s (raise it: "
                         "sudo systemctl set-property --runtime user-$(id -u)"
                         ".slice TasksMax=infinity, or sysctl kernel.threads-max)"
                         % (h, C, need, key, v))
        emit("  host %d: TasksMax %s, threads-max %s (need about %d)"
             % (h, vals.get("tasksmax", "?").strip(),
                vals.get("threadsmax", "?").strip(), need))

def write_report_quiet(args):
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):
        write_report(args)

if __name__ == "__main__":
    sys.exit(main())
