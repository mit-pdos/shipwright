#!/usr/bin/env python3

'Plots for the client benchmarks (matplotlib).'

import argparse
import csv
import pathlib
import statistics
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker

def read_rows(path):
    if str(path).endswith(".json"):
        import sweepdata
        data = sweepdata.load(path)
        if data is None:
            sys.exit("benchplot: %s is not a sweep data file (version %d)"
                     % (path, sweepdata.DATA_VERSION))
        return sweepdata.rows(data)
    with open(path) as f:
        return list(csv.DictReader(f))

def read_trials(path, lat="lat_mean_ms"):
    out = []
    for r in read_rows(path):
        if r.get("failed") == "1" or not r.get("throughput_ops"):
            continue
        out.append((int(r["clients"]), float(r["throughput_ops"]),
                    float(r[lat])))
    return out

def read_p99(path):
    out = {}
    for r in read_rows(path):
        if (r.get("failed") == "1" or not r.get("throughput_ops")
                or not r.get("lat_p99_ms")):
            continue
        out.setdefault(int(r["clients"]), []).append(float(r["lat_p99_ms"]))
    return out

LAT_COLUMN = {"mean": "lat_mean_ms", "median": "lat_p50_ms"}

def stats(xs):
    return statistics.median(xs), min(xs), max(xs)

OURS_COLORS = ["#DD8452", "#A8471A", "#F3B37E", "#6E2F0E"]

PAPER_WIDTH = 3.33
PAPER_RC = {"font.size": 8, "axes.labelsize": 8, "xtick.labelsize": 7,
            "ytick.labelsize": 7, "legend.fontsize": 7, "axes.linewidth": 0.6,
            "xtick.major.width": 0.6, "ytick.major.width": 0.6,
            "lines.linewidth": 1.2, "lines.markersize": 3.5,
            "pdf.fonttype": 42, "ps.fonttype": 42, "svg.fonttype": "path",
            "svg.hashsalt": "benchplot"}

def save_paper(fig, out, name):
    for ext, meta in (("pdf", {"CreationDate": None, "ModDate": None}),
                      ("svg", {"Date": None}), ("png", {})):
        fig.savefig(out / ("%s.%s" % (name, ext)), dpi=300,
                    bbox_inches="tight", pad_inches=0.01, metadata=meta)
    plt.close(fig)

def box(x0, x1, y0, y1):
    return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]

def hull(ps):
    ps = sorted(set(ps))
    if len(ps) < 3:
        return ps

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, hi = [], []
    for p in ps:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(ps):
        while len(hi) >= 2 and cross(hi[-2], hi[-1], p) <= 0:
            hi.pop()
        hi.append(p)
    return lo[:-1] + hi[:-1]

def sweep(args):
    out = pathlib.Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    by = {}
    for c, t, l in read_trials(args.csv, LAT_COLUMN[args.lat]):
        by.setdefault(c, []).append((t, l))
    p99s = read_p99(args.csv)
    pts = []
    for c in sorted(by):
        tp = stats([t for t, _ in by[c]])
        lat = stats([l for _, l in by[c]])
        pts.append((c, len(by[c]), tp, lat))
    p99 = [statistics.median(p99s[c]) if p99s.get(c) else None
           for c, *_ in pts]
    with open(out / "sweep.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["clients", "trials", "tput_median", "tput_min", "tput_max",
                    "lat_median_ms", "lat_min_ms", "lat_max_ms",
                    "lat_p99_median_ms"])
        for (c, n, tp, lat), q in zip(pts, p99):
            w.writerow([c, n] + ["%.2f" % v for v in tp + lat]
                       + ["" if q is None else "%.2f" % q])
    plt.rcParams.update(PAPER_RC)
    fig, ax = plt.subplots(figsize=(PAPER_WIDTH, 2.3))
    q99 = [(tp[0] / 1e3, lat[0], q) for (_, _, tp, lat), q in zip(pts, p99)
           if q is not None]
    if q99:
        ax.vlines([x for x, _, _ in q99], [y for _, y, _ in q99],
                  [q for *_, q in q99], color=OURS_COLORS[0], lw=0.6)
        ax.plot([x for x, _, _ in q99], [q for *_, q in q99], "o",
                mfc="white", mec=OURS_COLORS[0], mew=0.8, label="p99")
    ax.plot([tp[0] / 1e3 for _, _, tp, _ in pts], [lat[0] for *_, lat in pts],
            "o-", color=OURS_COLORS[0], label="median")
    if args.marker_legend:
        h, lab = ax.get_legend_handles_labels()
        ax.legend(h[::-1], lab[::-1], loc="upper left", frameon=False)
    ax.set_xlabel("throughput (k ops/s)")
    ax.set_ylabel("latency (ms)")
    if args.logy:
        ax.set_yscale("log")
    else:
        ax.set_ylim(bottom=0)
    ax.set_xlim(left=0)
    ax.grid(alpha=0.3)
    save_paper(fig, out, "sweep")
    for c, n, tp, lat in pts:
        print("%5d clients, %d trials: %9.1f ops/s [%9.1f, %9.1f]  %8.2f ms "
              "[%8.2f, %8.2f]" % ((c, n) + tp + lat))

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("sweep")
    s.add_argument("--out", required=True)
    s.add_argument("--title", default="")
    s.add_argument("--logy", action="store_true", help="log latency axis")
    s.add_argument("--marker-legend", action="store_true",
                   help="a legend: a filled dot is the median, an open dot the p99")
    s.add_argument("--lat", choices=sorted(LAT_COLUMN), default="mean",
                   help="each trial's latency drawn: its mean (the default) or "
                   "its median (lat_p50_ms)")
    s.add_argument("csv", help="clientbench.py's sweep-data.json, or a results.csv")
    args = p.parse_args()
    sweep(args)

if __name__ == "__main__":
    main()
