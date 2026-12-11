#!/usr/bin/env python3

import json, os, pathlib, statistics, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
sys.path.insert(0, str(HERE))
import clientbench as cb
import evalmeasure as em
import evalmon

def analyse(args, d, R, clients, client_hosts, row):
    per = {}
    for j in range(clients):
        o = cb.client_ops(d, R + j)
        if o:
            per[R + j] = sorted(o)
    out = {"run": d.name, "clients": clients, "throughput_ops": row.get("throughput_ops")}
    allh = list(range(R)) + client_hosts
    if per:
        t0 = statistics.median(v[0][0] for v in per.values())
        lo = t0 + args.ramp_up * 1e6
        hi = t0 + (args.seconds - args.ramp_down) * 1e6
        out["window_us"] = [lo, hi]
        out["monitor"] = evalmon.summary(evalmon.load(d, allh), lo / 1e6, hi / 1e6, client_hosts, R)
        m = em.measure(per, clients)
        out.update({k: m.get(k) for k in ("tc_us", "rate_first10", "rate_last10", "little_ms",
                                           "per_second_from_tc")})
    out["replica_events"] = evalmon.replica_events(cb.read_text, d, R)
    (d / "monitor.json").write_text(json.dumps(out, indent=1) + "\n")
    with open(pathlib.Path(args.outdir) / "monitor.jsonl", "a") as f:
        f.write(json.dumps({k: v for k, v in out.items() if k != "per_second_from_tc"}) + "\n")
    vc = sum(k.get("epoch", 0) for k in out["replica_events"].values())
    print("%s: %s ops/s; %s%s" % (d.name, row.get("throughput_ops"),
                                  evalmon.note(out.get("monitor", {})),
                                  "; %d view-change events" % vc if vc else ""), flush=True)

def pack_recorded(outdir):
    import hashlib
    import sweepdata
    data = sweepdata.load(outdir) or {}
    rec = {r["run"]: r for r in data.get("runs", []) if r.get("row")}
    for rj in sorted(outdir.glob("*/run.json")):
        d = rj.parent
        r = rec.get(d.name)
        if (d / "clients.tar.zst").exists() or r is None:
            continue
        if r["run_json_sha256"] != hashlib.sha256(rj.read_bytes()).hexdigest():
            continue
        subprocess.run([str(HERE / "packrun.sh"), str(d)])

def main():
    orig = cb.run_one

    def run_one(args, hosts, info, clients, trial, index):
        R = args.replicas
        client_hosts = list(args.client_host_ids)
        allh = list(range(R)) + client_hosts
        name = cb.run_name(args.label, clients, trial)
        evalmon.start(hosts, allh, R, name)
        row = orig(args, hosts, info, clients, trial, index)
        d = pathlib.Path(args.outdir) / name
        evalmon.fetch(hosts, allh, name, d)
        try:
            analyse(args, d, R, clients, client_hosts, row)
        except Exception as e:
            print("netbenchmon: %s: monitor summary failed: %r" % (name, e), flush=True)
        subprocess.run("gzip -f node*.out", shell=True, cwd=str(d))
        return row
    cb.run_one = run_one
    if os.environ.get("NB_PACK") == "1":
        orig_quiet = cb.write_report_quiet

        def write_report_quiet(args):
            orig_quiet(args)
            pack_recorded(pathlib.Path(args.outdir))
        cb.write_report_quiet = write_report_quiet
    sys.argv = ["clientbench.py"] + sys.argv[1:]
    return cb.main()

if __name__ == "__main__":
    sys.exit(main())
