#!/usr/bin/env python3

"Latency and bandwidth between EVERY pair of an address book's hosts over"

import argparse
import itertools
import json
import os
import pathlib
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import netbench as nb

PORT = 5201

def measure(hosts, book, outdir, pings=50, seconds=3, streams=4, log=print):
    H = len(book)
    ip = [b["private_ip"] for b in book]
    allh = list(range(H))
    out = {"hosts": [{"host": i, "private_ip": ip[i]} for i in allh],
           "pings": pings, "seconds": seconds, "streams": streams,
           "rtt_ms": {}, "gbps": {}}
    hosts.each(allh, lambda i: hosts.run(
        i, "command -v iperf3 >/dev/null || sudo dnf install -y -q iperf3 "
           ">/dev/null 2>&1; pkill -x iperf3; true", check=False, timeout=300))

    def ping_all(i):
        cmd = " ".join("(ping -c %d -i 0.2 -q %s | tail -1 | sed 's/^/%d /') &"
                       % (pings, ip[j], j) for j in allh if j != i) + " wait"
        res = {}
        for line in hosts.run(i, cmd, check=False, timeout=300).splitlines():
            m = re.match(r"(\d+) .*= ([\d.]+)/([\d.]+)/([\d.]+)/([\d.]+) ms", line)
            if m:
                res[int(m.group(1))] = dict(zip(("min", "avg", "max", "mdev"),
                                                map(float, m.groups()[1:])))
        return res
    for i, res in enumerate(hosts.each(allh, ping_all)):
        for j, v in res.items():
            out["rtt_ms"]["%d-%d" % (i, j)] = v

    def iperf(i, j, n):
        hosts.run(j, "iperf3 -s -1 -D -p %d" % PORT, check=False)
        txt = hosts.run(i, "sleep 0.3; iperf3 -c %s -p %d -t %d -P %d -J"
                        % (ip[j], PORT, seconds, n), check=False, timeout=60)
        try:
            return round(json.loads(txt)["end"]["sum_received"]["bits_per_second"] / 1e9, 2)
        except (ValueError, KeyError):
            hosts.run(j, "pkill -x iperf3; true", check=False)
            return None
    for i, j in itertools.combinations(allh, 2):
        rec = {"x1": iperf(i, j, 1), "x%d" % streams: iperf(i, j, streams)}
        out["gbps"]["%d-%d" % (i, j)] = rec
        log("netpairs: %d -> %d: rtt %s ms, %s Gbit/s" % (
            i, j, out["rtt_ms"].get("%d-%d" % (i, j), {}).get("avg"), rec))
    outdir = pathlib.Path(outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "netpairs.json").write_text(json.dumps(out, indent=1) + "\n")
    key = "x%d" % streams
    L = ["Every pair of hosts over the private IPs: ping (%d pings) RTT avg ms "
         "(row = from, column = to)" % pings,
         "     " + "".join("%7d" % j for j in allh)]
    for i in allh:
        L.append("%4d " % i + "".join(
            "%7s" % ("-" if i == j else
                     "%.3f" % out["rtt_ms"]["%d-%d" % (i, j)]["avg"]
                     if "%d-%d" % (i, j) in out["rtt_ms"] else "?")
            for j in allh))
    L += ["", "iperf3 TCP Gbit/s, %d s each, one pair at a time (i -> j): "
          "1 stream / %d streams" % (seconds, streams)]
    L += ["  %-6s %s / %s" % (k, v["x1"], v[key]) for k, v in out["gbps"].items()]
    rtts = sorted(v["avg"] for v in out["rtt_ms"].values())
    b1 = sorted(v["x1"] for v in out["gbps"].values() if v["x1"] is not None)
    bn = sorted(v[key] for v in out["gbps"].values() if v[key] is not None)
    missing = sum(1 for v in out["gbps"].values() if v["x1"] is None or v[key] is None)
    summary = "summary: %d pairs; RTT avg min/median/max %s ms; 1 stream %s, %d streams %s Gbit/s (min/median/max)%s" % (
        len(out["gbps"]),
        "%.3f/%.3f/%.3f" % (rtts[0], rtts[len(rtts) // 2], rtts[-1]) if rtts else "-",
        "%.2f/%.2f/%.2f" % (b1[0], b1[len(b1) // 2], b1[-1]) if b1 else "-", streams,
        "%.2f/%.2f/%.2f" % (bn[0], bn[len(bn) // 2], bn[-1]) if bn else "-",
        "; %d pairs not measured" % missing if missing else "")
    L.append(summary)
    (outdir / "netpairs.txt").write_text("\n".join(L) + "\n")
    log(summary)
    return out

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--addrbook", default="../addrbook.json")
    p.add_argument("--ssh-key", default=os.environ.get("NB_SSH_KEY") or os.path.expanduser("~/.ssh/consensus-key.pem"))
    p.add_argument("--ssh-user", default=os.environ.get("NB_SSH_USER") or "ec2-user")
    p.add_argument("--outdir", required=True)
    p.add_argument("--pings", type=int, default=50)
    p.add_argument("--seconds", type=int, default=3)
    p.add_argument("--streams", type=int, default=4)
    args = p.parse_args()
    book = json.loads(pathlib.Path(args.addrbook).read_text())
    hosts = nb.Hosts(args, book)
    try:
        measure(hosts, book, args.outdir, args.pings, args.seconds, args.streams,
                log=lambda s: print(s, flush=True))
    finally:
        hosts.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
