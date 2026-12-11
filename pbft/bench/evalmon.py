import csv, pathlib, re, time

import evalmeasure as em

HERE = pathlib.Path(__file__).resolve().parent
MON = "evalmon"

def start(hosts, allh, R, name):
    mdir = "%s/%s" % (MON, name)
    hosts.each(allh, lambda h: hosts.run(
        h, "pkill -f '^python3 (.*/)?mon[.]py'; rm -rf %s; mkdir -p %s; cat > %s/mon.py && cd %s && "
           "setsid -f python3 mon.py mon.csv 900 MONSTOP%s > /dev/null 2>&1 < /dev/null"
           % (MON, mdir, mdir, mdir, " threads" if h < R else ""),
        stdin=(HERE / "mon.py").read_bytes()))

def fetch(hosts, allh, name, d):
    mdir = "%s/%s" % (MON, name)

    def one(h):
        hosts.run(h, "touch %s/MONSTOP" % mdir, check=False)
        time.sleep(1.5)
        (pathlib.Path(d) / ("mon-host%d.csv" % h)).write_bytes(
            hosts.run(h, "cat %s/mon.csv" % mdir, binary=True, check=False))
    hosts.each(allh, one)

def load(d, allh):
    mon = {}
    for h in allh:
        p = pathlib.Path(d) / ("mon-host%d.csv" % h)
        if p.exists() and p.stat().st_size:
            mon[h] = list(csv.DictReader(p.open()))
    return mon

def summary(mon, lo_s, hi_s, client_hosts, R):
    m = em.monitor_summary(mon, lo_s, hi_s, client_hosts, list(range(R)))
    hs = m["hosts"]
    rep = [(hs[h]["tx_mbs"], h) for h in range(R) if h in hs]
    m["leader_host"] = max(rep)[1] if rep else None
    m["memory_alert"] = any(v["swap_mb_max"] > 0 or v["memavail_mb_min"] < 2000
                            for v in hs.values())
    return m

def replica_events(read_text, d, R):
    ev = {}
    for i in range(R):
        t = read_text(pathlib.Path(d) / ("node%d.out" % i)) or ""
        kinds = {}
        for m in re.finditer(r"^event (\S+) @ .*? UTC: node\d+ (.*)$", t, re.M):
            k = m.group(1)
            if k == "epoch" and "from=- " in m.group(2) + " ":
                k = "epoch-start"
            kinds[k] = kinds.get(k, 0) + 1
        ev[i] = kinds
    return ev

def note(m):
    lh = m.get("leader_host")
    return ("client CPU mean %s%% max %s%%; replicas' busiest thread %s%%, host CPU max %s%%%s; "
            "leader host %s (tx %s MB/s, top proc %s%%)" % (
                m.get("client_cpu_mean"), m.get("client_cpu_max"),
                m.get("replica_thread_max"), m.get("replica_cpu_max"), em.cb_note(m), lh,
                m.get("hosts", {}).get(lh, {}).get("tx_mbs") if lh is not None else None,
                m.get("hosts", {}).get(lh, {}).get("topproc_pct") if lh is not None else None))
