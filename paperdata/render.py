#!/usr/bin/env python3
"Render the artifact's data (the CSVs beside this script) as the paper's"

import argparse
import csv
import pathlib
import statistics
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

COLS = ["API", "Spec", "Runtime", "Impl.", "Proof"]
SYNC_ROWS = ["PBFT", "Simple Pay", "HotStuff", "Lib."]
ASYNC_ROWS = ["PB", "LB", "AC", "ABC", "Async. Lib."]
SYSTEMS = {"PBFT": "ours", "BFT-SMaRT": "bftsmart"}
SETTINGS = {"0/0": "0/0", "1K/1K": "1024/1024"}
NAMES = {"ours": "Shipwright PBFT", "bftsmart": "BFT-SMaRt"}

def read(path):
    with open(path) as f:
        return list(csv.DictReader(f))

def num(n):
    if n == "":
        return ""
    return "{:,}".format(int(n)).replace(",", "{,}")

def latex_table(rows, extra=None, caption="", label=""):
    L = [r"\begin{table}[t]", r"\centering", r"\small",
         r"\begin{tabular}{l" + "r" * len(COLS) + "}", r"\toprule",
         " & " + " & ".join(COLS) + r" \\", r"\midrule"]
    for r in rows:
        L.append(r[""] + " & " + " & ".join(num(r[c]) for c in COLS) + r" \\")
    if extra:
        L.append(r"\midrule")
        L.append(extra + r" \\")
    L += [r"\bottomrule", r"\end{tabular}"]
    if caption:
        L.append(r"\caption{%s}" % caption)
    if label:
        L.append(r"\label{%s}" % label)
    L.append(r"\end{table}")
    return "\n".join(L) + "\n"

def tables(data, out):
    rows = {r[""]: r for r in read(data / "codebase.csv")}
    rt = {r["language"]: r["lines"] for r in read(data / "runtime.csv")}
    (out / "codebase-sync.tex").write_text(latex_table(
        [rows[k] for k in SYNC_ROWS], None,
        "Lines of code of the PBFT stack and of HotStuff, which reuses PBFT's "
        "client and replication layers; HotStuff's row counts those layers "
        "again, as read by an auditor of HotStuff alone. Lib.'s Runtime is the runtime both are "
        "deployed on: %s lines of Lean and %s of C." % (num(rt["Lean"]), num(rt["C"])),
        "tab:codebase-sync"))
    (out / "codebase-async.tex").write_text(latex_table(
        [rows[k] for k in ASYNC_ROWS], None,
        "Lines of code of the asynchronous protocols.", "tab:codebase-async"))

def sweep(data, out):
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "results.csv"
        with open(path, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["clients", "trial", "throughput_ops", "lat_p50_ms", "lat_min_ms",
                        "lat_max_ms", "lat_p99_ms", "failed"])
            for r in read(data / "eval-pay.csv"):
                w.writerow([r["num-clients"], r.get("trial", ""), r["throughput"],
                            r["median-latency"], r["min-latency"], r["max-latency"],
                            r["p99-latency"], 0])
        subprocess.run([sys.executable, str(HERE / "benchplot.py"), "sweep", "--lat", "median", "--marker-legend",
                        "--out", str(out), str(path)], check=True)

def compare(data, out):
    import evalreport as er
    by = {}
    for r in read(data / "eval-compare.csv"):
        k = (SYSTEMS[r["protocol"]], SETTINGS[r["workload"]], "", int(r["num-clients"]))
        by.setdefault(k, []).append(r)
    pts = {k: {"tput": statistics.median(float(r["throughput"]) for r in rs),
               "lat_p50_ms": statistics.median(float(r["median-latency"]) for r in rs),
               "lat_p99_ms": statistics.median(float(r["p99-latency"]) for r in rs)}
           for k, rs in by.items()}
    er.plot_compare(out, pts, names=NAMES, marker_legend=True)

def tail(data, out, clients=1600):
    import evalreport as er
    tput = {(SYSTEMS[r["protocol"]], r["trial"]): float(r["throughput"])
            for r in read(data / "eval-compare.csv")
            if int(r["num-clients"]) == clients and SETTINGS[r["workload"]] == "1024/1024"}
    runs = {}
    for r in read(data / "eval-tail.csv"):
        key = (SYSTEMS[r["protocol"]], r.get("trial", "1"))
        run = runs.setdefault(key, {"system": key[0], "setting": "1024/1024", "series": "",
                                    "clients": clients, "valid": True, "trial": int(key[1]),
                                    "throughput": tput[key], "client_medians_ms": {}})
        run["client_medians_ms"][r.get("client", str(len(run["client_medians_ms"])))] = \
            float(r["median-latency"])
    er.plot_hist(out, list(runs.values()), clients, names=NAMES, xmin=0)
    er.plot_hist_dev(out, list(runs.values()), clients, names=NAMES)

def facts(data, out):
    med = statistics.median
    L = []
    pbft = {r[""]: r for r in read(data / "codebase.csv")}["PBFT"]
    L.append("PBFT's top-level statement: %d lines of code (API %s + Spec %s)"
             % (int(pbft["API"]) + int(pbft["Spec"]), pbft["API"], pbft["Spec"]))
    by = {}
    for r in read(data / "eval-pay.csv"):
        by.setdefault(int(r["num-clients"]), []).append(r)
    c, rs = max(by.items(), key=lambda kv: med(float(r["throughput"]) for r in kv[1]))
    L.append("PBFT with payments, maximum throughput: %.1f ops/s at %d clients, median "
             "latency %.2f ms, p99 %.2f ms" % (
                 med(float(r["throughput"]) for r in rs), c,
                 med(float(r["median-latency"]) for r in rs),
                 med(float(r["p99-latency"]) for r in rs)))
    cmp = {}
    for r in read(data / "eval-compare.csv"):
        if int(r["num-clients"]) == 1600:
            cmp.setdefault((r["protocol"], r["workload"]), []).append(r)
    for (p, w), rs in sorted(cmp.items()):
        L.append("%s %s at 1600 clients: throughput %.1f ops/s" % (
            p, w, med(float(r["throughput"]) for r in rs)))
    rs = cmp.get(("BFT-SMaRT", "1K/1K"), [])
    if rs:
        L.append("BFT-SMaRT 1K/1K at 1600 clients: median latency %.2f ms, p99 %.2f ms" % (
            med(float(r["median-latency"]) for r in rs),
            med(float(r["p99-latency"]) for r in rs)))
    L.append("(each the median over the trials of the trials' values)")
    (out / "facts.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L))

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--data", default=str(HERE))
    p.add_argument("--out")
    a = p.parse_args()
    data = pathlib.Path(a.data)
    out = pathlib.Path(a.out) if a.out else data / "rendered"
    out.mkdir(parents=True, exist_ok=True)
    tables(data, out)
    sweep(data, out)
    compare(data, out)
    tail(data, out)
    facts(data, out)
    print("rendered into %s" % out)

if __name__ == "__main__":
    main()
