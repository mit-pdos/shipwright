#!/usr/bin/env python3
import sys, pathlib, re, collections, json
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import profanalyse as pa
root = pathlib.Path(sys.argv[1])

def throughput(sd):
    for f in sd.rglob("eval.json"):
        return json.loads(f.read_text())["throughput"]
    for f in sd.rglob("result.json"):
        return json.loads(f.read_text())["throughput"]
    for f in sd.rglob("monitor.json"):
        return json.loads(f.read_text())["throughput_ops"]

tput = {s: float(throughput(root / s)) for s in ["bs-0-0", "bs-1024-1024", "ours-0-0", "ours-1024-1024", "ours-pay"]
        if (root / s).exists()}
def grp(n):
    n = re.sub(r"\d+", "#", n)
    if n.startswith("New I/O server worker"): return "netty workers (client I/O + RSA verify)"
    if n.startswith("Sender for") or n.startswith("Receiver for"): return "replica links (send/recv)"
    if n.startswith("sender#") : return "client senders"
    return n
for s, tp in tput.items():
    rows = {}
    for h in range(4):
        side = root / s / "side" / ("host%d" % h)
        th, dt = pa.cpu_threads(side)
        if not dt: continue
        hs = pa.host_stat(side, dt)
        names = pa.jstack_names(side)[0] if s.startswith("bs") else {}
        g = collections.Counter()
        for tid, nm, c in th: g[grp(names.get(tid, nm))] += c / dt
        rows[h] = (hs, g)
    leader = max(rows, key=lambda h: rows[h][0].get("tx_MBs", 0))
    fol = next(h for h in rows if h != leader)
    print("\n%s  (%d ops/s; leader host %d, follower host %d)" % (s, tp, leader, fol))
    for role, h in (("leader", leader), ("follower", fol)):
        hs, g = rows[h]
        tot = sum(g.values())
        print("  %-8s host CPU %3.0f%%  tx %5.1f MB/s rx %5.1f MB/s  process %.2f cores = %.1f us/op" % (role, hs["cpu_pct"], hs["tx_MBs"], hs["rx_MBs"], tot, tot / tp * 1e6))
        for k, v in g.most_common(6):
            if v > 0.02: print("      %-45s %5.0f%% core  %5.1f us/op" % (k, 100 * v, v / tp * 1e6))
