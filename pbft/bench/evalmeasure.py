import statistics

WARM, WIN, TRAIL = 45.0, 60.0, 5.0

def pct(sorted_vals, p):
    if not sorted_vals:
        return None
    k = (len(sorted_vals) - 1) * p / 100.0
    i = int(k)
    j = min(i + 1, len(sorted_vals) - 1)
    return sorted_vals[i] + (sorted_vals[j] - sorted_vals[i]) * (k - i)

def measure(ops, expected_clients, run_end_us=None):
    per = {c: v for c, v in ops.items() if v}
    r = {"clients_expected": expected_clients, "clients_reporting": len(per)}
    if not per:
        r["valid_reasons"] = ["no client completed an operation"]
        return r
    firsts = [min(e for e, _ in v) for v in per.values()]
    tc = max(firsts)
    t_first = min(firsts)
    lo, hi = tc + WARM * 1e6, tc + (WARM + WIN) * 1e6
    last = max(max(e for e, _ in v) for v in per.values())
    run_end = run_end_us or last
    lats = sorted(l for v in per.values() for e, l in v if lo <= e < hi)
    n_first = sum(1 for v in per.values() for e, _ in v if lo <= e < lo + 10e6)
    n_last = sum(1 for v in per.values() for e, _ in v if hi - 10e6 <= e < hi)
    sec = {}
    for v in per.values():
        for e, _ in v:
            s = int((e - tc) // 1e6)
            if s >= -5:
                sec[s] = sec.get(s, 0) + 1
    span = max(sec) if sec else 0
    r.update({
        "tc_us": tc, "ramp_s": round((tc - t_first) / 1e6, 2),
        "window": [lo, hi],
        "ops_total": sum(len(v) for v in per.values()),
        "ops_window": len(lats),
        "throughput": round(len(lats) / WIN, 1),
        "lat_mean_ms": round(statistics.fmean(lats), 3) if lats else None,
        "lat_p50_ms": round(pct(lats, 50), 3) if lats else None,
        "lat_p99_ms": round(pct(lats, 99), 3) if lats else None,
        "rate_first10": round(n_first / 10.0, 1),
        "rate_last10": round(n_last / 10.0, 1),
        "little_ms": round(expected_clients / (len(lats) / WIN) * 1000, 3) if lats else None,
        "per_second_from_tc": [sec.get(s, 0) for s in range(-5, span + 1)],
        "lasts_to_s_after_tc": round((run_end - tc) / 1e6, 1),
    })
    reasons = []
    if len(per) < expected_clients:
        reasons.append("%d of %d clients completed an operation" % (len(per), expected_clients))
    if run_end < hi + TRAIL * 1e6:
        reasons.append("run ends %.1f s after tc, before tc + 110" % ((run_end - tc) / 1e6))
    r["valid_reasons"] = reasons
    return r

def steady_start(per_second, median_tail=30, tol=0.05, avg=10):
    ps = per_second[5:5 + int(WARM + WIN)]
    if len(ps) < median_tail + avg:
        return None
    ref = statistics.median(ps[-median_tail:])
    mas = [sum(ps[i:i + avg]) / avg for i in range(len(ps) - avg + 1)]
    for i in range(len(mas)):
        if all(abs(m - ref) <= tol * ref for m in mas[i:]):
            return i
    return None

SAT_THREAD_PCT = 90.0
SAT_HOST_PCT = 90.0

def cb_note(m):
    if m.get("client_bound") is None:
        return ""
    if m["client_bound"]:
        return " CLIENT-BOUND (replicas have headroom%s)" % (
            "; client hosts > 70% CPU" if m.get("client_hosts_busy") else "")
    return " server-saturated (replica hosts %s)" % m.get("replicas_saturated")

def monitor_summary(mon, lo_s, hi_s, client_hosts, replica_hosts=None):
    out = {}
    for h, rows in mon.items():
        w = [x for x in rows if lo_s <= float(x["t"]) < hi_s]
        if not w:
            continue
        f = lambda k: round(statistics.fmean(float(x[k]) for x in w), 1)
        out[h] = {"cpu_pct": f("cpu_pct"), "maxcore_pct": f("maxcore_pct"),
                  "topproc_pct": f("topproc_pct"), "rx_mbs": f("rx_mbs"), "tx_mbs": f("tx_mbs"),
                  "rss_mb_max": max(int(x["rss_mb"]) for x in w),
                  "memavail_mb_min": min(int(x["memavail_mb"]) for x in w),
                  "swap_mb_max": max(int(x["swap_mb"]) for x in w)}
        tt = [float(x["topthread_pct"]) for x in w if float(x.get("topthread_pct") or -1) >= 0]
        if tt:
            out[h]["topthread_pct"] = round(statistics.fmean(tt), 1)
    ch = [out[h]["cpu_pct"] for h in client_hosts if h in out]
    if replica_hosts is None:
        replica_hosts = [h for h in out if h < min(client_hosts or [0])]
    rh = [out[h] for h in replica_hosts if h in out]
    thr = [v["topthread_pct"] for v in rh if "topthread_pct" in v]
    sat = [h for h in replica_hosts if h in out and (
        out[h].get("topthread_pct", 0) >= SAT_THREAD_PCT or out[h]["cpu_pct"] >= SAT_HOST_PCT)]
    return {"hosts": out,
            "client_cpu_mean": round(statistics.fmean(ch), 1) if ch else None,
            "client_cpu_max": max(ch) if ch else None,
            "client_hosts_busy": bool(ch) and max(ch) > 70.0,
            "replica_cpu_max": max(v["cpu_pct"] for v in rh) if rh else None,
            "replica_thread_max": max(thr) if thr else None,
            "replicas_saturated": sat,
            "client_bound": (not sat) if (rh and thr) else None}
