#!/usr/bin/env python3
import os, sys, time

def cpus():
    out = {}
    for l in open("/proc/stat"):
        if l.startswith("cpu"):
            f = l.split(); v = list(map(int, f[1:9]))
            out[f[0]] = (sum(v), v[3] + v[4])
    return out

def net():
    rx = tx = 0
    for l in open("/proc/net/dev").readlines()[2:]:
        name, rest = l.split(":", 1)
        if name.strip() == "lo": continue
        f = rest.split(); rx += int(f[0]); tx += int(f[8])
    return rx, tx

def mem():
    m = {}
    for l in open("/proc/meminfo"):
        k, v = l.split(":"); m[k] = int(v.split()[0])
    return m["MemAvailable"] // 1024, (m["SwapTotal"] - m["SwapFree"]) // 1024

def procs():
    out = {}
    for p in os.listdir("/proc"):
        if not p.isdigit(): continue
        try:
            comm = open("/proc/%s/comm" % p).read().strip()
            if comm not in ("java", "server") and not comm.startswith("ld-linux"): continue
            st = open("/proc/%s/stat" % p).read().rsplit(")", 1)[1].split()
            out[p] = (int(st[11]) + int(st[12]), int(st[21]) * 4096)
        except OSError:
            pass
    return out

def threads(pids):
    out = {}
    for p in pids:
        try:
            tids = os.listdir("/proc/%s/task" % p)
        except OSError:
            continue
        for t in tids:
            try:
                st = open("/proc/%s/task/%s/stat" % (p, t)).read().rsplit(")", 1)[1].split()
                out[t] = int(st[11]) + int(st[12])
            except OSError:
                pass
    return out

def main():
    path, secs, stopf = sys.argv[1], float(sys.argv[2]), sys.argv[3]
    thr = len(sys.argv) > 4 and sys.argv[4] == "threads"
    hz = os.sysconf("SC_CLK_TCK")
    f = open(path, "w", buffering=1)
    f.write("t,cpu_pct,maxcore_pct,memavail_mb,swap_mb,rx_mbs,tx_mbs,rss_mb,topproc_pct,topthread_pct\n")
    c0, n0, p0, t0 = cpus(), net(), procs(), time.time()
    h0 = threads(p0) if thr else {}
    end = t0 + secs
    while time.time() < end and not os.path.exists(stopf):
        time.sleep(1 - (time.time() - t0) % 1)
        c1, n1, p1, t1 = cpus(), net(), procs(), time.time()
        h1 = threads(p1) if thr else {}
        dt = t1 - t0
        busy = {}
        for k in c1:
            dtot = c1[k][0] - c0[k][0]
            busy[k] = 100.0 * (dtot - (c1[k][1] - c0[k][1])) / dtot if dtot > 0 else 0.0
        cores = [v for k, v in busy.items() if k != "cpu"]
        top = max([(p1[p][0] - p0[p][0]) / hz / dt * 100 for p in p1 if p in p0] or [0])
        topt = max([(h1[t] - h0[t]) / hz / dt * 100 for t in h1 if t in h0] or [0]) if thr else -1
        ma, sw = mem()
        f.write("%.1f,%.1f,%.1f,%d,%d,%.2f,%.2f,%d,%.0f,%.0f\n" % (
            t1, busy["cpu"], max(cores), ma, sw, (n1[0] - n0[0]) / dt / 1e6,
            (n1[1] - n0[1]) / dt / 1e6, sum(v[1] for v in p1.values()) // 2**20, top, topt))
        c0, n0, p0, t0, h0 = c1, n1, p1, t1, h1

main()
