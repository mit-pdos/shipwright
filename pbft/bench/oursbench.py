#!/usr/bin/env python3

import argparse, json, os, pathlib, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
sys.path.insert(0, str(HERE))
import clientbench as cb
import evalmeasure as em
import evalmon

R = 4
H = 12
BOOK = pathlib.Path(os.environ.get("EVAL_ADDRBOOK") or HERE.parent.parent / "addrbook.json")
NODE = "--sparse-clients --unsafe-macs --unsafe-rsa-requests --rsa-dir rsa"
REPLICA = "--readers 1 --lazy-macs --pool-ring 3 --rsa-ring 2 --self-precheck --ownvec 2"

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--clients", nargs="+", type=int, required=True)
    p.add_argument("--app", choices=["pay", "null"], default="pay")
    p.add_argument("--req-size", type=int, default=0)
    p.add_argument("--rep-size", type=int, default=0)
    p.add_argument("--max-batch", type=int, default=None,
                   help="the leader's --max-batch (0: no cap); default $OURS_MAX_BATCH_<req>_<rep>, "
                        "else $OURS_MAX_BATCH, else 400 (2014's maxbatchsize)")
    p.add_argument("--ppspeculate", type=int, default=None,
                   help="the leader's fresh pre-prepares undecided at once; default "
                        "$OURS_PPSPECULATE_<req>_<rep>, else $OURS_PPSPECULATE, else 1 (the server's default)")
    p.add_argument("--series", default="",
                   help="a series name for the report (evalreport.py), e.g. a configuration "
                        "outside the plan's; empty: the plan's")
    p.add_argument("--seconds", type=int, default=150,
                   help="every node's --timeout; must cover tc + 110 s")
    p.add_argument("--trial", type=int, default=1)
    p.add_argument("--outdir", default=str(HERE / "results"))
    p.add_argument("--server", default=str(HERE.parent / ".lake/build/bin/server"))
    p.add_argument("--port", type=int, default=16000)
    p.add_argument("--pool", type=int, default=int(os.environ.get("OURS_POOL") or 5),
                   help="the replicas' signing pool (default $OURS_POOL, else 5)")
    p.add_argument("--perf-hosts", type=int, nargs="*", default=[])
    p.add_argument("--perf-delay", type=float, default=40)
    p.add_argument("--perf-seconds", type=float, default=30)
    p.add_argument("--perf-freq", type=int, default=999)
    p.add_argument("--dry-run", action="store_true")
    a = p.parse_args()
    global H
    try:
        H = len(json.loads(BOOK.read_text())) - R
    except OSError:
        if not a.dry_run:
            raise
        H = 12
    if a.max_batch is None:
        a.max_batch = int(os.environ.get("OURS_MAX_BATCH_%d_%d" % (a.req_size, a.rep_size))
                          or os.environ.get("OURS_MAX_BATCH") or 400)
    if a.ppspeculate is None:
        a.ppspeculate = int(os.environ.get("OURS_PPSPECULATE_%d_%d" % (a.req_size, a.rep_size))
                            or os.environ.get("OURS_PPSPECULATE") or 1)
    label = "ours-pay" if a.app == "pay" else "ours-null-%d-%d" % (a.req_size, a.rep_size)
    outdir = pathlib.Path(a.outdir) / label
    argv = ["clientbench.py", "--outdir", str(outdir), "--label", label, "--server", a.server,
            "--keygen", str(HERE.parent.parent / "framework/.lake/build/bin/keygen"),
            "--addrbook", str(BOOK),
            "--replicas", str(R), "--client-hosts", str(H), "--clients"] + [str(c) for c in a.clients] + [
            "--trials", str(a.trial), "--seconds", str(a.seconds), "--cooldown", "5",
            "--pool", str(a.pool), "--port", str(a.port), "--cduration", "40000", "--vduration0", "100000",
            "--allotment", "16", "--period", "1000", "--window", "2000",
            "--app", a.app, "--req-size", str(a.req_size), "--rep-size", str(a.rep_size),
            "--unsafe-2014-keys", "rsa", "--node-flags=" + NODE, "--replica-flags=%s --max-batch %d --ppspeculate %d" % (REPLICA, a.max_batch, a.ppspeculate), "--append"]
    for e in (os.environ.get("OURS_REMOTE_ENV") or "").split():
        argv += ["--remote-env", e]
    if a.perf_hosts:
        argv += ["--perf-hosts"] + [str(h) for h in a.perf_hosts] + [
            "--perf-delay", str(a.perf_delay), "--perf-seconds", str(a.perf_seconds),
            "--perf-freq", str(a.perf_freq)]
    if a.dry_run:
        argv += ["--dry-run"]
    orig = cb.run_one

    def run_one(args, hosts, info, clients, trial, index):
        if trial != a.trial:
            return {"failed": 0}
        args.fetch_trim = True
        name = cb.run_name(args.label, clients, trial)
        allh = list(range(R + H))
        evalmon.start(hosts, allh, R, name)
        row = orig(args, hosts, info, clients, trial, index)
        d = outdir / name
        evalmon.fetch(hosts, allh, name, d)
        analyse(d, R, clients, label, trial, row, a)
        subprocess.run("gzip -f node*.out", shell=True, cwd=str(d))
        return row
    cb.run_one = run_one
    sys.argv = argv
    cb.main()

def cb_note(m):
    return em.cb_note(m)

def analyse(d, R, C, label, trial, row, a):
    ops = {}
    for j in range(C):
        o = cb.client_ops(d, R + j)
        if o:
            ops[R + j] = o
    r = em.measure(ops, C)
    r.update({"system": "ours", "name": d.name, "label": label, "clients": C, "trial": trial,
              "app": a.app, "req": a.req_size, "rep": a.rep_size, "max_batch": a.max_batch, "ppspeculate": a.ppspeculate,
              "series": a.series})
    reasons = list(r.get("valid_reasons", []))
    if int(row.get("failed") or 0):
        reasons.append("clientbench: " + row.get("note", ""))
    ev = evalmon.replica_events(cb.read_text, d, R)
    for i, kinds in ev.items():
        if kinds.get("epoch"):
            reasons.append("replica %d: %d epoch (view change) events" % (i, kinds["epoch"]))
    r["replica_events"] = ev
    mon = evalmon.load(d, range(R + H))
    if r.get("window"):
        lo, hi = r["window"]
        r["monitor"] = evalmon.summary(mon, lo / 1e6, hi / 1e6, list(range(R, R + H)), R)
        if r["monitor"]["memory_alert"]:
            reasons.append("memory alert")
        if r["monitor"]["leader_host"] is not None:
            r["leader_host"] = r["monitor"]["leader_host"]
    r["steady_start_s"] = em.steady_start(r.get("per_second_from_tc", []))
    r["valid"] = not reasons
    r["valid_reasons"] = reasons
    (d / "eval.json").write_text(json.dumps(r, indent=1) + "\n")
    with open(pathlib.Path(a.outdir) / "results.jsonl", "a") as f:
        f.write(json.dumps({k: v for k, v in r.items() if k != "per_second_from_tc"}) + "\n")
    m = r.get("monitor", {})
    lh = r.get("leader_host")
    print("%s: %s ops/s (first 10 s %s, last 10 s %s), mean %s ms, p50 %s, p99 %s; client CPU mean %s%% max %s%%; replicas' busiest thread %s%%, host CPU max %s%%%s; "
          "leader host %s top proc %s%%; steady from tc+%s s; %s" % (
              d.name, r.get("throughput"), r.get("rate_first10"), r.get("rate_last10"), r.get("lat_mean_ms"),
              r.get("lat_p50_ms"), r.get("lat_p99_ms"), m.get("client_cpu_mean"), m.get("client_cpu_max"),
              m.get("replica_thread_max"), m.get("replica_cpu_max"), cb_note(m), lh,
              m.get("hosts", {}).get(lh, {}).get("topproc_pct") if lh is not None else None,
              r.get("steady_start_s"), "VALID" if r["valid"] else "INVALID: " + "; ".join(reasons)), flush=True)

if __name__ == "__main__":
    main()
