#!/usr/bin/env python3
"The evaluation's report (make netbench-compare): statistics and plots over"

import argparse
import csv
import json
import math
import pathlib
import re
import statistics
import struct
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
sys.path.insert(0, str(HERE))
import evalmeasure as em

STATS = [("mean", "lat_mean_ms"), ("min", "lat_min_ms"), ("median", "lat_p50_ms"),
         ("p75", "lat_p75_ms"), ("p90", "lat_p90_ms"), ("p99", "lat_p99_ms"),
         ("p99.9", "lat_p999_ms"), ("max", "lat_max_ms")]
SETTINGS = [("ours", "0/0"), ("ours", "1024/1024"), ("ours", "payments"),
            ("bftsmart", "0/0"), ("bftsmart", "1024/1024")]
NAMES = {"ours": "ours", "bftsmart": "BFT-SMaRt"}
OURS_COLOR = "#DD8452"
BFTSMART_COLOR = "#4C72B0"
STYLE = {"0/0": ":", "1024/1024": "-"}
CACHE_VERSION = 4
DATA_VERSION = 1

def read_ops(path):
    rec = struct.Struct(">iqqi")
    if str(path).endswith(".gz"):
        import gzip
        b = gzip.decompress(path.read_bytes())
    else:
        b = path.read_bytes()
    for off in range(0, len(b) - len(b) % rec.size, rec.size):
        yield rec.unpack_from(b, off)

def window_ops(kind, d, res):
    lo, hi = res["window"]
    per = {}
    if kind == "bftsmart":
        for p in sorted(d.glob("host*/c*.ops")) + sorted(d.glob("host*/c*.ops.gz")):
            for cid, s, e, _ in read_ops(p):
                if lo <= e < hi:
                    per.setdefault(cid, []).append((e - s) / 1000.0)
    else:
        import clientbench as cb
        for j in range(res["clients"]):
            ops = cb.client_ops(d, 4 + j) or []
            per[4 + j] = [l for e, l in ops if lo <= e < hi]
    return per

def run_stats(kind, d):
    resf = d / ("result.json" if kind == "bftsmart" else "eval.json")
    res = json.loads(resf.read_text())
    cache = d / "stats.json"
    if cache.exists():
        c = json.loads(cache.read_text())
        if c.get("version") == CACHE_VERSION and c.get("source_mtime") == resf.stat().st_mtime:
            return c
    if kind == "bftsmart":
        setting = "%d/%d" % (res["req"], res["rep"])
    else:
        setting = "payments" if res.get("app") == "pay" else "%d/%d" % (res["req"], res["rep"])
    m = res.get("monitor", {})
    out = {"version": CACHE_VERSION, "source_mtime": resf.stat().st_mtime,
           "system": kind, "setting": setting, "clients": res["clients"],
           "series": res.get("series") or "",
           "max_batch": res.get("max_batch"), "ppspeculate": res.get("ppspeculate"),
           "trial": res["trial"], "run": d.name, "dir": str(d),
           "valid": bool(res.get("valid")), "valid_reasons": res.get("valid_reasons", []),
           "throughput": res.get("throughput"),
           "client_cpu_mean": m.get("client_cpu_mean"), "client_cpu_max": m.get("client_cpu_max"),
           "client_bound": m.get("client_bound") if "client_hosts_busy" in m else None,
           "client_hosts_busy": bool(m["client_hosts_busy"] if "client_hosts_busy" in m
                                     else m.get("client_bound")),
           "replica_thread_max": m.get("replica_thread_max"),
           "replica_cpu_max": m.get("replica_cpu_max") if m.get("replica_cpu_max") is not None else
               max([v["cpu_pct"] for h, v in (m.get("hosts") or {}).items() if int(h) < 4] or [None],
                   key=lambda x: -1 if x is None else x),
           "replicas_saturated": " ".join(str(h) for h in m.get("replicas_saturated") or []),
           "rate_first10": res.get("rate_first10"), "rate_last10": res.get("rate_last10")}
    if res.get("window"):
        per = window_ops(kind, d, res)
        lats = sorted(x for v in per.values() for x in v)
        if lats:
            out.update({"lat_mean_ms": statistics.fmean(lats), "lat_min_ms": lats[0],
                        "lat_p50_ms": em.pct(lats, 50), "lat_p75_ms": em.pct(lats, 75),
                        "lat_p90_ms": em.pct(lats, 90), "lat_p99_ms": em.pct(lats, 99),
                        "lat_p999_ms": em.pct(lats, 99.9), "lat_max_ms": lats[-1]})
        out["client_means_ms"] = {str(c): statistics.fmean(v) for c, v in per.items() if v}
        out["client_medians_ms"] = {str(c): statistics.median(v) for c, v in per.items() if v}
        out["clients_without_ops"] = sum(1 for v in per.values() if not v)
    cache.write_text(json.dumps(out) + "\n")
    return out

def find_runs(raws):
    runs = []
    for raw in raws:
        raw = pathlib.Path(raw)
        for f in sorted(raw.rglob("result.json")):
            if "calibration" in f.relative_to(raw).parts:
                continue
            if re.match(r"bs-\d+-\d+-c\d+-t\d+$", f.parent.name):
                runs.append(("bftsmart", f.parent))
        for f in sorted(raw.rglob("eval.json")):
            if "calibration" in f.relative_to(raw).parts:
                continue
            runs.append(("ours", f.parent))
    return runs

def build_notes(raws):
    notes = []
    for raw in raws:
        try:
            b = json.loads((pathlib.Path(raw) / "build.json").read_text())
        except (OSError, ValueError):
            continue
        notes.append("Ours: %s (server sha256 %s, ordering sha256 %s)." % (
            b.get("note"), (b.get("server_sha256") or "?")[:16],
            (b.get("order_sha256") or "?")[:16]))
    return notes

def points(rows):
    by = {}
    for r in rows:
        if r["valid"] and r.get("lat_mean_ms") is not None:
            by.setdefault((r["system"], r["setting"], r.get("series", ""), r["clients"]), []).append(r)
    out = {}
    for k, rs in by.items():
        p = {"trials": len(rs), "client_bound": any(r["client_bound"] for r in rs),
             "cb_known": any(r.get("client_bound") is not None for r in rs),
             "client_hosts_busy": any(r.get("client_hosts_busy") for r in rs),
             "replica_thread_max": max((r.get("replica_thread_max") or 0) for r in rs),
             "replica_cpu_max": max((r.get("replica_cpu_max") or 0) for r in rs),
             "tput": statistics.median(r["throughput"] for r in rs),
             "tput_min": min(r["throughput"] for r in rs),
             "tput_max": max(r["throughput"] for r in rs),
             "lat_mean_min": min(r["lat_mean_ms"] for r in rs),
             "lat_mean_max": max(r["lat_mean_ms"] for r in rs),
             "client_cpu_max": max((r["client_cpu_max"] or 0) for r in rs)}
        for _, key in STATS:
            p[key] = statistics.median(r[key] for r in rs)
        out[k] = p
    return out

def series_list(pts):
    have = sorted({(s, st, se) for (s, st, se, _) in pts})
    order = {k: i for i, k in enumerate(SETTINGS)}
    return sorted(have, key=lambda k: (order.get((k[0], k[1]), len(order)), k[2]))

def data_key(r):
    return "%s|%s|%s" % (r["system"], r.get("series", ""), r["run"])

def merge_data(path, raws):
    rows, notes = {}, []
    if path.exists():
        d = json.loads(path.read_text())
        rows = {data_key(r): r for r in d.get("rows", [])}
        notes = d.get("notes", [])
    found = 0
    for kind, d in find_runs(raws):
        try:
            r = run_stats(kind, d)
        except (OSError, ValueError, KeyError) as e:
            print("skipping %s: %s" % (d, e), file=sys.stderr)
            continue
        rows[data_key(r)] = r
        found += 1
    out = sorted(rows.values(), key=lambda r: (r["system"], r["setting"], r.get("series", ""),
                                                r["clients"], r["trial"]))
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps({"version": DATA_VERSION, "notes": build_notes(raws) or notes,
                               "rows": out}) + "\n")
    tmp.replace(path)
    print("%s: %d runs (%d read from raw directories)" % (path, len(out), found), file=sys.stderr)
    return out

def write_tables(out, rows, pts, notes=()):
    with open(out / "runs.csv", "w", newline="") as f:
        cols = ["system", "setting", "series", "clients", "trial", "run", "max_batch", "ppspeculate",
                "valid", "throughput"] + \
            [k for _, k in STATS] + ["client_cpu_mean", "client_cpu_max", "client_hosts_busy",
                                     "replica_thread_max", "replica_cpu_max", "replicas_saturated",
                                     "client_bound",
                                     "rate_first10", "rate_last10", "valid_reasons"]
        w = csv.DictWriter(f, cols, extrasaction="ignore")
        w.writeheader()
        for r in sorted(rows, key=lambda r: (r["system"], r["setting"], r.get("series", ""), r["clients"],
                                             r["trial"])):
            w.writerow(dict(r, valid_reasons="; ".join(r["valid_reasons"])))
    with open(out / "summary.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["system", "setting", "series", "clients", "trials", "tput_median", "tput_min", "tput_max"]
                   + [k for _, k in STATS] + ["client_cpu_max", "client_hosts_busy",
                                               "replica_thread_max", "replica_cpu_max", "client_bound"])
        for (s, st, se, c), p in sorted(pts.items()):
            w.writerow([s, st, se, c, p["trials"], "%.1f" % p["tput"], "%.1f" % p["tput_min"],
                        "%.1f" % p["tput_max"]] + ["%.3f" % p[k] for _, k in STATS]
                       + ["%.1f" % p["client_cpu_max"], int(p["client_hosts_busy"]),
                          "%.1f" % p["replica_thread_max"], "%.1f" % p["replica_cpu_max"],
                          int(p["client_bound"]) if p["cb_known"] else ""])
    L = ["Each statistic is the median over a point's valid trials; latency in ms over "
         "every client's operations in the window [tc + 45 s, tc + 105 s]; thread: the replicas' "
         "busiest server thread (% of a core, the max over replicas of its window mean), "
         "replica: the busiest replica host's CPU; CB: client-bound, no replica saturated "
         "(thread and host below 90%) in some trial, so the servers had capacity left; SAT: "
         "saturated in every trial; ?: not measured (a run before the replicas' thread "
         "monitor); client CPU: the busiest client host, * above 70% in some trial (the "
         "earlier client-bound rule)."] + list(notes) + [""]
    for s, st, se in series_list(pts):
        keys = sorted(c for (s2, st2, se2, c) in pts if (s2, st2, se2) == (s, st, se))
        L.append("%s %s%s" % (NAMES[s], st if st == "payments" else "null " + st if s == "ours" else st,
                              ", series %s" % se if se else ""))
        L.append("%7s %6s %24s " % ("clients", "trials", "ops/s med [min, max]")
                 + " ".join("%9s" % n for n, _ in STATS) + "  client CPU  thread  replica  bound")
        for c in keys:
            p = pts[(s, st, se, c)]
            L.append("%7d %6d %24s " % (c, p["trials"], "%.0f [%.0f, %.0f]" % (
                p["tput"], p["tput_min"], p["tput_max"]))
                + " ".join("%9.2f" % p[k] for _, k in STATS)
                + "  %9s  %5.0f%%  %6.0f%%  %s" % (
                    "%.0f%%%s" % (p["client_cpu_max"], "*" if p["client_hosts_busy"] else ""),
                    p["replica_thread_max"], p["replica_cpu_max"],
                    ("CB" if p["client_bound"] else "SAT") if p["cb_known"] else "?"))
        L.append("")
    bad = [r for r in rows if not r["valid"]]
    if bad:
        L.append("Invalid runs (left out):")
        L += ["  %s (%s): %s" % (r["run"], r["dir"], "; ".join(r["valid_reasons"])) for r in bad]
    (out / "summary.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L))

def plot_compare(out, pts, names=None, marker_legend=False):
    names = dict(NAMES, **(names or {}))
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import matplotlib.lines
    import benchplot as bp
    plt.rcParams.update(bp.PAPER_RC)
    fig, ax = plt.subplots(figsize=(bp.PAPER_WIDTH, 2.6))
    drawn_sys, drawn_style = {}, {}
    by_sys = {}
    for (s2, st2, se2, c) in pts:
        by_sys.setdefault(st2, {}).setdefault(s2, set()).add(c)
    common = {st2: set.intersection(*d.values()) for st2, d in by_sys.items()}
    for s, st, se in series_list(pts):
        if st == "payments":
            continue
        keys = sorted(c for (s2, st2, se2, c) in pts
                      if (s2, st2, se2) == (s, st, se) and c in common[st])
        if not keys:
            continue
        col = OURS_COLOR if s == "ours" else BFTSMART_COLOR
        style = STYLE[st] if not se else "-."
        ps = [pts[(s, st, se, c)] for c in keys]
        xs = [p["tput"] / 1e3 for p in ps]
        ys = [p["lat_p50_ms"] for p in ps]
        p99 = [p["lat_p99_ms"] for p in ps]
        ax.vlines(xs, ys, p99, color=col, lw=0.6)
        ax.plot(xs, p99, "o", color=col, markerfacecolor="white", markeredgewidth=0.8)
        ax.plot(xs, ys, "o" + style, color=col)
        drawn_sys.setdefault(s, col)
        drawn_style.setdefault(se or st, style)
    ax.set_xlabel("throughput (k ops/s)")
    ax.set_ylabel("latency (ms)")
    ax.set_xlim(left=0)
    ax.set_ylim(bottom=0)
    ax.grid(alpha=0.3)
    L2 = matplotlib.lines.Line2D
    h = [L2([], [], color=c, lw=4, solid_capstyle="butt", label=names[s])
         for s, c in drawn_sys.items()]
    h += [L2([], [], color="#666666", linestyle=st, label=k.replace("1024", "1K"))
          for k, st in sorted(drawn_style.items(), key=lambda kv: kv[0] != "1024/1024")]
    if marker_legend:
        h += [L2([], [], color="#666666", marker="o", linestyle="", label="median"),
              L2([], [], color="#666666", marker="o", linestyle="", markerfacecolor="white",
                 markeredgewidth=0.8, label="p99")]
    ax.legend(handles=h, loc="upper left", frameon=False)
    bp.save_paper(fig, out, "compare")

def representative(runs):
    rs = sorted(runs, key=lambda r: (float(r["throughput"]), r["trial"]))
    return rs[(len(rs) - 1) // 2]

def plot_hist(out, rows, clients, names=None, xmin=None):
    names = dict(NAMES, **(names or {}))
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
    import benchplot as bp
    sel = {s: sorted([r for r in rows if r["system"] == s and r["setting"] == "1024/1024"
                      and not r.get("series")
                      and r["clients"] == clients and r["valid"] and r.get("client_medians_ms")],
                     key=lambda r: r["trial"]) for s in ("ours", "bftsmart")}
    if not (sel["ours"] and sel["bftsmart"]):
        print("no histogram: need valid 1024/1024 runs of both systems at %d clients, with "
              "per-client medians (re-read from --raw)" % clients)
        return
    rep = {s: representative(rs) for s, rs in sel.items()}
    print("histogram at %d clients, 1024/1024: representative trials (median throughput) %s"
          % (clients, ", ".join("%s t%d (%.1f ops/s)" % (s, r["trial"], float(r["throughput"]))
                                for s, r in rep.items())))
    allv = [v for r in rep.values() for v in r["client_medians_ms"].values()]
    raw = (max(allv) - min(allv)) / 50 or 1.0
    mag = 10 ** math.floor(math.log10(raw))
    width = next(m * mag for m in (1, 2, 5, 10) if m * mag >= raw)
    k0 = math.floor(min(allv) / width)
    k1 = math.floor(max(allv) / width) + 1
    edges = np.array([k * width for k in range(k0, k1 + 1)])
    plt.rcParams.update(bp.PAPER_RC)
    fig, ax = plt.subplots(figsize=(bp.PAPER_WIDTH, 2.3))
    for s in ("ours", "bftsmart"):
        col = OURS_COLOR if s == "ours" else BFTSMART_COLOR
        vals = list(rep[s]["client_medians_ms"].values())
        peak = np.histogram(vals, bins=edges)[0].max()
        ax.hist(vals, bins=edges, weights=[1.0 / peak] * len(vals),
                color=col, alpha=0.6, lw=0, label=names[s])
    ax.set_yticks([])
    ax.grid(alpha=0.3, axis="x")
    ax.legend(frameon=False, loc="upper right" if xmin is None else "upper left")
    ax.set_xlabel("latency (ms)")
    ax.set_xlim(edges[0] if xmin is None else xmin, edges[-1])
    ax.set_ylim(bottom=0)
    bp.save_paper(fig, out, "hist-%d-1024" % clients)
    with open(out / ("hist-%d-1024.csv" % clients), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["bucket_lo_ms", "bucket_hi_ms"] + ["%s_t%d" % (s, r["trial"]) for s in sel for r in sel[s]]
                   + ["%s_plotted_t%d" % (s, rep[s]["trial"]) for s in sel])
        counts = [np.histogram(list(r["client_medians_ms"].values()), bins=edges)[0] for s in sel for r in sel[s]]
        counts += [np.histogram(list(rep[s]["client_medians_ms"].values()), bins=edges)[0] for s in sel]
        for i in range(len(edges) - 1):
            w.writerow(["%.3f" % edges[i], "%.3f" % edges[i + 1]] + [int(c[i]) for c in counts])
    return {s: r["trial"] for s, r in rep.items()}

def plot_hist_dev(out, rows, clients, names=None):
    names = dict(NAMES, **(names or {}))
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
    import benchplot as bp
    sel = {s: sorted([r for r in rows if r["system"] == s and r["setting"] == "1024/1024"
                      and not r.get("series")
                      and r["clients"] == clients and r["valid"] and r.get("client_medians_ms")],
                     key=lambda r: r["trial"]) for s in ("ours", "bftsmart")}
    if not (sel["ours"] and sel["bftsmart"]):
        print("no deviation histogram: need valid 1024/1024 runs of both systems at %d clients" % clients)
        return

    def devs(r):
        v = list(r["client_medians_ms"].values())
        m = float(np.median(v))
        return [x - m for x in v]
    allv = [d for rs in sel.values() for r in rs for d in devs(r)]
    raw = (max(allv) - min(allv)) / 50 or 1.0
    mag = 10 ** math.floor(math.log10(raw))
    width = next(m * mag for m in (1, 2, 5, 10) if m * mag >= raw)
    k0 = math.floor(min(allv) / width)
    k1 = math.floor(max(allv) / width) + 1
    edges = np.array([k * width for k in range(k0, k1 + 1)])
    plt.rcParams.update(bp.PAPER_RC)
    fig, ax = plt.subplots(figsize=(bp.PAPER_WIDTH, 2.3))
    for s in ("ours", "bftsmart"):
        col = OURS_COLOR if s == "ours" else BFTSMART_COLOR
        vals = [d for r in sel[s] for d in devs(r)]
        peak = np.histogram(vals, bins=edges)[0].max()
        ax.hist(vals, bins=edges, weights=[1.0 / peak] * len(vals),
                color=col, alpha=0.6, lw=0, label=names[s])
    ax.set_yticks([])
    ax.grid(alpha=0.3, axis="x")
    ax.legend(frameon=False, loc="upper right")
    ax.set_xlabel("latency less the trial's median (ms)")
    ax.set_xlim(edges[0], edges[-1])
    ax.set_ylim(bottom=0)
    bp.save_paper(fig, out, "hist-dev-%d-1024" % clients)
    with open(out / ("hist-dev-%d-1024.csv" % clients), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["bucket_lo_ms", "bucket_hi_ms"] + ["%s_t%d" % (s, r["trial"]) for s in sel for r in sel[s]]
                   + ["%s_all" % s for s in sel])
        counts = [np.histogram(devs(r), bins=edges)[0] for s in sel for r in sel[s]]
        counts += [np.histogram([d for r in sel[s] for d in devs(r)], bins=edges)[0] for s in sel]
        for i in range(len(edges) - 1):
            w.writerow(["%.3f" % edges[i], "%.3f" % edges[i + 1]] + [int(c[i]) for c in counts])

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--raw", nargs="*", default=[])
    p.add_argument("--data", help="the data file (default <first --raw>/compare-data.json)")
    p.add_argument("--out", required=True)
    p.add_argument("--hist-clients", type=int, default=1600)
    p.add_argument("--no-plots", action="store_true")
    a = p.parse_args()
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    if not a.data and not a.raw:
        p.error("need --raw or --data")
    data = pathlib.Path(a.data or pathlib.Path(a.raw[0]) / "compare-data.json")
    rows = merge_data(data, a.raw)
    notes = build_notes(a.raw)
    if not notes and data.exists():
        notes = json.loads(data.read_text()).get("notes", [])
    pts = points(rows)
    write_tables(out, rows, pts, notes)
    if not a.no_plots:
        plot_compare(out, pts)
        plot_hist(out, rows, a.hist_clients)
        plot_hist_dev(out, rows, a.hist_clients)

if __name__ == "__main__":
    main()
