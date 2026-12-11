#!/usr/bin/env python3

'Measure the network between the hosts of an address book, briefly, before'

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import netbench as nb

PORT = 5201

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--addrbook", default="../addrbook.json")
    p.add_argument("--ssh-key", default=os.environ.get("NB_SSH_KEY") or os.path.expanduser("~/.ssh/consensus-key.pem"))
    p.add_argument("--ssh-user", default=os.environ.get("NB_SSH_USER") or "ec2-user")
    p.add_argument("--outdir", required=True)
    p.add_argument("--from", dest="src", type=int, default=0)
    p.add_argument("--pings", type=int, default=20)
    p.add_argument("--seconds", type=int, default=3)
    p.add_argument("--streams", type=int, default=4)
    p.add_argument("--all-pairs", action="store_true",
                   help="then every pair of hosts too (netpairs.py)")
    p.add_argument("--pair-pings", type=int, default=50)
    args = p.parse_args()
    book = json.loads(pathlib.Path(args.addrbook).read_text())
    hosts = nb.Hosts(args, book)
    which = list(range(len(book)))
    src = args.src
    others = [i for i in which if i != src]
    out = {"from": src, "from_ip": book[src]["private_ip"], "hosts": []}
    try:
        hosts.each(which, lambda i: hosts.run(
            i, "command -v iperf3 >/dev/null || sudo dnf install -y -q iperf3 "
               ">/dev/null 2>&1; pkill -f '[i]perf3 -s' ; true", check=False,
            timeout=300))

        def ping(i):
            txt = hosts.run(src, "ping -c %d -i 0.2 -q %s | tail -1"
                            % (args.pings, book[i]["private_ip"]), check=False)
            m = re.search(r"= ([\d.]+)/([\d.]+)/([\d.]+)/([\d.]+) ms", txt)
            return dict(zip(("min", "avg", "max", "mdev"),
                            map(float, m.groups()))) if m else None
        pings = hosts.each(others, ping)

        def iperf(i, streams):
            hosts.run(i, "iperf3 -s -1 -D -p %d" % PORT, check=False)
            txt = hosts.run(src, "sleep 0.5; iperf3 -c %s -p %d -t %d -P %d -J"
                            % (book[i]["private_ip"], PORT, args.seconds,
                               streams), check=False, timeout=60)
            try:
                end = json.loads(txt)["end"]
                return round(end["sum_received"]["bits_per_second"] / 1e9, 2)
            except (ValueError, KeyError):
                return None
        for i, pg in zip(others, pings):
            rec = {"host": i, "private_ip": book[i]["private_ip"],
                   "rtt_ms": pg,
                   "gbps_1_stream": iperf(i, 1),
                   "gbps_%d_streams" % args.streams: iperf(i, args.streams)}
            out["hosts"].append(rec)
    finally:
        hosts.close()
    outdir = pathlib.Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "network.json").write_text(json.dumps(out, indent=1) + "\n")
    L = ["Network, measured from host %d (%s) over the private IPs before the "
         "runs: ping (%d pings) round trip, and iperf3 TCP bandwidth for %d s "
         "with 1 and %d streams" % (src, out["from_ip"], args.pings,
                                     args.seconds, args.streams),
         "  %-4s %-15s %28s %10s %10s" % ("host", "private IP",
                                         "RTT ms min/avg/max/mdev",
                                         "Gbit/s x1", "x%d" % args.streams)]
    key = "gbps_%d_streams" % args.streams
    for r in out["hosts"]:
        rtt = r["rtt_ms"]
        L.append("  %-4d %-15s %28s %10s %10s" % (
            r["host"], r["private_ip"],
            "%.3f/%.3f/%.3f/%.3f" % (rtt["min"], rtt["avg"], rtt["max"],
                                     rtt["mdev"]) if rtt else "-",
            r["gbps_1_stream"] if r["gbps_1_stream"] is not None else "-",
            r[key] if r[key] is not None else "-"))
    (outdir / "network.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L))
    if args.all_pairs:
        import netpairs
        hosts = nb.Hosts(args, book)
        try:
            netpairs.measure(hosts, book, outdir, args.pair_pings, args.seconds,
                             args.streams, log=lambda s: print(s, flush=True))
        finally:
            hosts.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
