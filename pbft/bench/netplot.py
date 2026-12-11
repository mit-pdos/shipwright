#!/usr/bin/env python3

import csv
import json
import html
import math
import pathlib
import statistics
import sys

COLORS = {"serial": "#2563eb", "parallel": "#d97706"}
NODE_COLORS = ["#2563eb", "#d97706", "#059669", "#7c3aed", "#dc2626",
               "#0891b2", "#db2777", "#65a30d", "#4b5563", "#ea580c"]
W, H = 720, 360
ML, MR, MT, MB = 70, 150, 40, 50

def nice_ticks(lo, hi, n=5):
    if hi <= lo:
        hi = lo + 1
    raw = (hi - lo) / n
    mag = 10 ** math.floor(math.log10(raw))
    step = min((s * mag for s in (1, 2, 2.5, 5, 10) if s * mag >= raw),
               default=10 * mag)
    start = math.floor(lo / step + 1e-9) * step
    end = math.ceil(hi / step - 1e-9) * step
    count = int(round((end - start) / step))
    return [round(start + k * step, 10) for k in range(count + 1)]

def fmt(v):
    return ("%d" % v) if abs(v - round(v)) < 1e-9 else ("%g" % v)

MARK_COLORS = {"epoch": "#dc2626", "conn": "#6b7280"}

def chart(title, xlabel, ylabel, series, markers=()):
    pts = [p for s in series for p in s[4]]
    if not pts:
        return None
    xmax = max([x for x, _ in pts] + [x for x, _ in markers]) or 1
    ymax = max(y for _, y in pts) or 1
    xt = nice_ticks(0, xmax)
    yt = nice_ticks(0, ymax)
    x1, y1 = xt[-1], yt[-1]
    pw, ph = W - ML - MR, H - MT - MB

    def sx(x):
        return ML + pw * x / x1

    def sy(y):
        return MT + ph * (1 - y / y1)
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" '
           'viewBox="0 0 %d %d" font-family="system-ui, sans-serif" '
           'font-size="12">' % (W, H, W, H),
           '<rect width="100%" height="100%" fill="#ffffff"/>',
           '<defs><clipPath id="plot"><rect x="%d" y="%d" width="%d" '
           'height="%d"/></clipPath></defs>' % (ML, MT - 2, pw, ph + 4),
           '<text x="%d" y="22" font-size="15" font-weight="600" '
           'fill="#111827">%s</text>' % (ML, html.escape(title))]
    for t in yt:
        out.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" stroke="#e5e7eb"/>'
                   % (ML, ML + pw, sy(t), sy(t)))
        out.append('<text x="%d" y="%.1f" text-anchor="end" fill="#4b5563" '
                   'dy="4">%s</text>' % (ML - 6, sy(t), fmt(t)))
    for t in xt:
        out.append('<line x1="%.1f" x2="%.1f" y1="%d" y2="%d" stroke="#9ca3af"/>'
                   % (sx(t), sx(t), MT + ph, MT + ph + 4))
        out.append('<text x="%.1f" y="%d" text-anchor="middle" '
                   'fill="#4b5563">%s</text>' % (sx(t), MT + ph + 18, fmt(t)))
    out.append('<line x1="%d" x2="%d" y1="%d" y2="%d" stroke="#6b7280"/>'
               % (ML, ML + pw, MT + ph, MT + ph))
    out.append('<text x="%.1f" y="%d" text-anchor="middle" fill="#374151">%s'
               '</text>' % (ML + pw / 2, H - 10, html.escape(xlabel)))
    out.append('<text transform="translate(16 %.1f) rotate(-90)" '
               'text-anchor="middle" fill="#374151">%s</text>'
               % (MT + ph / 2, html.escape(ylabel)))
    for x, kind in markers:
        out.append('<line x1="%.1f" x2="%.1f" y1="%d" y2="%d" stroke="%s" '
                   'stroke-width="1.5" stroke-dasharray="5 4"/>'
                   % (sx(x), sx(x), MT, MT + ph, MARK_COLORS[kind]))
    legend = 0
    for kind in sorted({k for _, k in markers}):
        ly = MT + 10 + 18 * legend
        out.append('<line x1="%d" x2="%d" y1="%d" y2="%d" stroke="%s" '
                   'stroke-width="1.5" stroke-dasharray="5 4"/>'
                   % (ML + pw + 14, ML + pw + 34, ly, ly, MARK_COLORS[kind]))
        out.append('<text x="%d" y="%d" dy="4" fill="#374151">%s</text>'
                   % (ML + pw + 40, ly, "epoch change" if kind == "epoch"
                      else "connection event"))
        legend += 1
    for label, color, width, opacity, points in series:
        if not points:
            continue
        d = " ".join("%s%.1f,%.1f" % ("M" if k == 0 else "L", sx(x), sy(y))
                     for k, (x, y) in enumerate(points))
        out.append('<path d="%s" fill="none" stroke="%s" stroke-width="%g" '
                   'stroke-opacity="%g" stroke-linejoin="round" '
                   'clip-path="url(#plot)"/>' % (d, color, width, opacity))
        if label:
            ly = MT + 10 + 18 * legend
            out.append('<line x1="%d" x2="%d" y1="%d" y2="%d" stroke="%s" '
                       'stroke-width="%g" stroke-opacity="%g"/>'
                       % (ML + pw + 14, ML + pw + 34, ly, ly, color, width,
                          opacity))
            out.append('<text x="%d" y="%d" dy="4" fill="#374151">%s</text>'
                       % (ML + pw + 40, ly, html.escape(label)))
            legend += 1
    out.append("</svg>")
    return "\n".join(out)

def read_rows(path):
    try:
        with open(path, newline="") as f:
            return list(csv.DictReader(f))
    except OSError:
        return []

METRICS = [
    ("throughput", "throughput_cps", "commits / s (whole cluster)",
     "throughput over the run"),
    ("latency", "lat_mean_ms", "mean latency, ms", "mean latency over the run"),
    ("p99", "lat_p99_ms", "p99 latency, ms", "p99 latency over the run"),
]

def read_pairs(path):
    pairs = []
    try:
        for line in path.read_text().splitlines():
            head, _, tail = line.strip().partition(",")
            try:
                pairs.append((int(head), int(tail)))
            except ValueError:
                pass
    except OSError:
        pass
    return pairs

NODE_FIELDS = ["run", "trial", "workload", "mode", "nodes", "node", "t_s",
               "commits", "throughput_cps", "lat_mean_ms"]

def node_timeline(outdir, bucket, seconds):
    rows = []
    for r in read_rows(outdir / "results.csv"):
        if r.get("profiled") == "1":
            continue
        for i in range(int(r["nodes"])):
            pairs = read_pairs(outdir / r["run"] / ("node%d.dat" % i))
            if not pairs:
                continue
            first = min(start for start, _ in pairs)
            buckets = {}
            for start, end in pairs:
                buckets.setdefault(int((end - first) / 1e6 // bucket),
                                   []).append((end - start) / 1000.0)
            for b in sorted(buckets):
                if (b + 1) * bucket > seconds + bucket / 2:
                    continue
                lats = buckets[b]
                rows.append({
                    "run": r["run"], "trial": r["trial"],
                    "workload": r["workload"], "mode": r["mode"],
                    "nodes": r["nodes"], "node": i, "t_s": b * bucket,
                    "commits": len(lats),
                    "throughput_cps": "%.2f" % (len(lats) / bucket),
                    "lat_mean_ms": "%.1f" % statistics.fmean(lats)})
    with open(outdir / "node-timeline.csv", "w", newline="") as f:
        w = csv.DictWriter(f, NODE_FIELDS)
        w.writeheader()
        w.writerows(rows)
    return rows

def by_node_plots(outdir, plots, rows, marks=None):
    marks = marks or {}
    made = []
    groups = {}
    for r in rows:
        groups.setdefault((int(r["nodes"]), r["workload"], r["mode"]),
                          []).append(r)
    for (nodes, workload, mode), mine in sorted(groups.items()):
        loop = "pay, closed loop" if workload == "pay" else "kv, open loop"
        for key, column, ylabel in (
                ("throughput", "throughput_cps", "commits / s (this node)"),
                ("latency", "lat_mean_ms", "mean latency, ms")):
            series = []
            for i in range(nodes):
                runs = {}
                for r in mine:
                    if int(r["node"]) == i:
                        runs.setdefault(r["run"], []).append(
                            (float(r["t_s"]), float(r[column])))
                if not runs:
                    continue
                color = NODE_COLORS[i % len(NODE_COLORS)]
                for name in sorted(runs):
                    series.append((None, color, 1, 0.3, sorted(runs[name])))
                by_t = {}
                for pts in runs.values():
                    for t, v in pts:
                        by_t.setdefault(t, []).append(v)
                mean = [(t, statistics.fmean(v)) for t, v in sorted(by_t.items())]
                series.append(("node %d, %.1f" % (
                    i, statistics.fmean(v for _, v in mean)), color, 2.5, 1,
                    mean))
            runs = {r["run"] for r in mine}
            svg = chart("%s by node: %s, %d nodes, %s" % (
                "throughput" if key == "throughput" else "mean latency",
                loop, nodes, mode), "seconds into the run", ylabel, series,
                [m for run in sorted(runs) for m in marks.get(run, [])])
            if svg:
                name = "%s-n%d-%s-by-node-%s.svg" % (workload, nodes, mode, key)
                (plots / name).write_text(svg + "\n")
                made.append(name)
    return made

def run_markers(outdir):
    marks = {}
    for e in read_rows(outdir / "events.csv"):
        if e["phase"] != "run" or e["t_s"] == "":
            continue
        if e["kind"] == "epoch":
            if e["detail"].startswith("from=- "):
                continue
            kind = "epoch"
        elif e["kind"].startswith(("inbound", "outbound")):
            kind = "conn"
        else:
            continue
        marks.setdefault(e["run"], []).append((float(e["t_s"]), kind))
    return marks

def plot(outdir):
    outdir = pathlib.Path(outdir)
    rows = read_rows(outdir / "timeline.csv")
    marks = run_markers(outdir)
    plots = outdir / "plots"
    plots.mkdir(exist_ok=True)
    groups = {}
    for r in rows:
        if r.get("profiled") == "1":
            continue
        groups.setdefault((int(r["nodes"]), r["workload"]), []).append(r)
    made = []
    for (nodes, workload), mine in sorted(groups.items()):
        loop = ("pay, closed loop" if workload == "pay"
                else "kv, open loop")
        for key, column, ylabel, what in METRICS:
            series = []
            for mode in ("serial", "parallel"):
                runs = {}
                for r in mine:
                    if r["mode"] == mode and r[column] != "":
                        runs.setdefault(r["run"], []).append(
                            (float(r["t_s"]), float(r[column])))
                if not runs:
                    continue
                color = COLORS[mode]
                for name in sorted(runs):
                    series.append((None, color, 1, 0.35, sorted(runs[name])))
                by_t = {}
                for pts in runs.values():
                    for t, v in pts:
                        by_t.setdefault(t, []).append(v)
                series.append(("%s, mean of %d" % (mode, len(runs)), color, 2.5,
                               1, [(t, statistics.fmean(v))
                                   for t, v in sorted(by_t.items())]))
            runs = {r["run"] for r in mine}
            svg = chart("%s: %s, %d nodes" % (what, loop, nodes),
                        "seconds into the run", ylabel, series,
                        [m for run in sorted(runs) for m in marks.get(run, [])])
            if svg:
                name = "%s-n%d-%s.svg" % (workload, nodes, key)
                (plots / name).write_text(svg + "\n")
                made.append(name)
    bucket, seconds = 10.0, float("inf")
    try:
        cfg = json.loads((outdir / "config.json").read_text())
        bucket, seconds = float(cfg["bucket"]), float(cfg["seconds"])
    except (OSError, ValueError, KeyError):
        pass
    by_node = by_node_plots(outdir, plots, node_timeline(outdir, bucket,
                                                         seconds), marks)
    summary = ""
    if (outdir / "summary.txt").exists():
        summary = (outdir / "summary.txt").read_text()
    page = ["<!doctype html><html><head><meta charset='utf-8'>",
            "<title>Network benchmark</title>",
            "<style>body{font-family:system-ui,sans-serif;margin:16px;"
            "background:#fff;color:#111}img{max-width:100%;height:auto;"
            "border:1px solid #e5e7eb;margin:6px 0}pre{font-size:12px;"
            "overflow-x:auto}</style></head><body>",
            "<h1>Network benchmark</h1>",
            "<p>Thin lines are trials, thick lines their mean; blue is serial, "
            "orange parallel.  Dashed red lines are epoch changes, dashed grey "
            "ones connection events, during any trial.</p>"]
    page += ["<img src='%s' alt='%s'>" % (n, n) for n in made]
    if by_node:
        page.append("<h2>By node</h2><p>Each colour is a node, thin lines "
                    "its trials, thick their mean; the legend gives the "
                    "mean over the run.</p>")
        page += ["<img src='%s' alt='%s'>" % (n, n) for n in by_node]
    page.append("<h2>Summary</h2><pre>%s</pre></body></html>"
                % html.escape(summary))
    (plots / "index.html").write_text("\n".join(page) + "\n")
    return made + by_node

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: netplot.py <outdir>")
    made = plot(sys.argv[1])
    print("%d plots in %s" % (len(made), pathlib.Path(sys.argv[1]) / "plots"))
