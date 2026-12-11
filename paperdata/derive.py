#!/usr/bin/env python3
"The artifact's data for publication (`make data`, `make data"

import argparse
import collections
import csv
import json
import os
import pathlib
import statistics
import sys

SW_CLIENTS = [1600, 800, 400, 200, 100, 10, 1]
SW_TRIALS = 5
EV_CLIENTS = [1600, 800, 400, 200, 100, 10, 1]
EV_TRIALS = 5
EV_SYSTEMS = [("ours", "PBFT"), ("bftsmart", "BFT-SMaRT")]
EV_SETTINGS = [("0/0", "0/0"), ("1024/1024", "1K/1K")]
TAIL_CLIENTS = 1600
TAIL_SETTING = "1024/1024"

ROWS = [
    ("PBFT", [("pbft", "rsm_interface")], {"pbft"}, None),
    ("Simple Pay", [("pbft", "simple_payments")], {"pbft"}, ("pbft", "rsm_interface")),
    ("HotStuff", [("hotstuff", "hotstuff_topLevel")], {"hotstuff", "pbft"}, None),
    ("PB", [("pbcast", "pb_topLevel")], {"pb"}, None),
    ("LB", [("pbcast", "lb_topLevel")], {"pb"}, ("pbcast", "pb_topLevel")),
    ("AC", [("abc", "ac_topLevel")], {"abc"}, None),
    ("ABC", [("abc", "abc_topLevel")], {"abc"}, ("abc", "ac_topLevel")),
]
LIB_RUNS = [("pbft", "rsm_interface"), ("pbft", "simple_payments"),
            ("hotstuff", "hotstuff_topLevel")]
LIB_PKGS = {"framework"}
ASYNC_RUNS = [("pbcast", "pb_topLevel"), ("pbcast", "lb_topLevel"),
              ("abc", "ac_topLevel"), ("abc", "abc_topLevel")]
ASYNC_PKGS = {"framework", "async"}
RUNTIME_RUN = ("pbft", "rsm_interface")

COLS = ["API", "Spec", "Runtime", "Impl.", "Proof"]

def column(cell, role):
    _, cat, trust = cell.rsplit("-", 2)
    if trust == "statement":
        return "API" if cat == "executable" else "Spec"
    if trust == "checked":
        return "Impl." if cat == "executable" else "Proof"
    if trust in ("modeled", "foreign"):
        return "Runtime" if role == "driver" else None
    raise ValueError("cell %s?" % cell)

def read_loc(lean4, pkgdir, run):
    path = lean4 / pkgdir / "tcb" / run / "loc.tsv"
    if not path.exists():
        sys.exit("derive: no %s (make -C %s tcb)" % (path, pkgdir))
    out = {}
    with open(path) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            fn = os.path.normpath(os.path.join(pkgdir, row["file"]))
            for line in range(int(row["first"]), int(row["last"]) + 1):
                out[(fn, line)] = (row["cell"], row["role"])
    return out

def pkg_of(cell):
    return cell.rsplit("-", 2)[0]

def count_row(lines, pkgs, base=None, skip=frozenset()):
    n = dict.fromkeys(COLS, 0)
    for key, (cell, role) in lines.items():
        if pkg_of(cell) not in pkgs or key in skip:
            continue
        if base is not None and key in base:
            bcell, _ = base[key]
            _, bcat, btrust = bcell.rsplit("-", 2)
            if btrust != "statement":
                continue
            col = "Impl." if bcat == "executable" else "Proof"
        else:
            col = column(cell, role)
        if col:
            n[col] += 1
    return n

def c_ours(lean4, pkgdir, run, pkgs):
    path = lean4 / pkgdir / "tcb" / run / "c-sources.txt"
    total = 0
    with open(path) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["package"].lower() in pkgs and row["lines of code"] != "-":
                total += int(row["lines of code"])
    return total

def runtime(lean4, lib):
    lean = sum(1 for cell, role in lib.values()
               if pkg_of(cell) == "framework" and column(cell, role) == "Runtime")
    return lean, c_ours(lean4, *RUNTIME_RUN, {"framework"})

def codebase(lean4, out):
    loc = {}

    def get(r):
        if r not in loc:
            loc[r] = read_loc(lean4, *r)
        return loc[r]
    rows = []
    for name, runs, pkgs, base in ROWS:
        (r,) = runs
        rows.append((name, count_row(get(r), pkgs, get(base) if base else None)))
    lib = {}
    for r in LIB_RUNS:
        for k, v in get(r).items():
            if pkg_of(v[0]) in LIB_PKGS:
                lib.setdefault(k, v)
    lean, c = runtime(lean4, lib)
    librow = count_row(lib, LIB_PKGS)
    librow["Runtime"] = lean + c
    rows.append(("Lib.", librow))
    alib = {}
    for r in ASYNC_RUNS:
        for k, v in get(r).items():
            if pkg_of(v[0]) in ASYNC_PKGS:
                alib.setdefault(k, v)
    rows.append(("Async. Lib.", count_row(alib, ASYNC_PKGS, skip=set(lib))))
    with open(out / "codebase.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow([""] + COLS)
        for name, n in rows:
            w.writerow([name] + [n[c] for c in COLS])
    with open(out / "runtime.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["language", "lines"])
        w.writerow(["Lean", lean])
        w.writerow(["C", c])
    return rows, (lean, c)

def bench_paths(lean4):
    b = lean4 / "pbft" / "bench"
    return {"sweep": b / "results" / "sweep" / "sweep-data.json",
            "sweep_report": b / "reports" / "netbench" / "report.txt",
            "compare": b / "reports" / "compare" / "compare-data.json",
            "compare_report": b / "reports" / "compare" / "runs.csv"}

def sweep_rows(lean4):
    sys.path.insert(0, str(lean4 / "pbft" / "bench"))
    import sweepdata
    data = sweepdata.load(bench_paths(lean4)["sweep"])
    if data is None:
        return None
    return [r for r in sweepdata.rows(data)
            if r.get("failed") != "1" and r.get("throughput_ops")]

def compare_rows(lean4):
    d = json.loads(bench_paths(lean4)["compare"].read_text())
    return [r for r in d["rows"] if r["valid"] and not r.get("series")]

def check(lean4):
    p = bench_paths(lean4)
    bad = []
    for k, fix in (("sweep", "make netbench (or make netbench-data)"),
                   ("compare", "make netbench-compare")):
        if not p[k].exists():
            bad.append("netbench%s: no %s (%s)" % ("" if k == "sweep" else "-compare",
                                                   p[k], fix))
    if bad:
        return bad
    rows = sweep_rows(lean4)
    if rows is None:
        return ["netbench: %s is not a sweep data file of this version" % p["sweep"]]
    have = collections.Counter(int(r["clients"]) for r in rows)
    for c in SW_CLIENTS:
        if have[c] < SW_TRIALS:
            bad.append("netbench: %d good trials at %d clients, want %d (make netbench)"
                       % (have[c], c, SW_TRIALS))
    if not p["sweep_report"].exists() or \
            p["sweep_report"].stat().st_mtime < p["sweep"].stat().st_mtime:
        bad.append("netbench: %s is older than %s (make -C pbft netbench-report)"
                   % (p["sweep_report"], p["sweep"]))
    rows = compare_rows(lean4)
    have = collections.Counter((r["system"], r["setting"], r["clients"]) for r in rows)
    for s, _ in EV_SYSTEMS:
        for st, _ in EV_SETTINGS:
            for c in EV_CLIENTS:
                if have[(s, st, c)] < EV_TRIALS:
                    bad.append("netbench-compare: %d valid trials of %s %s at %d clients, "
                               "want %d (make netbench-compare)"
                               % (have[(s, st, c)], s, st, c, EV_TRIALS))
    for r in rows:
        if (r["setting"], r["clients"]) == (TAIL_SETTING, TAIL_CLIENTS) and \
                len(r.get("client_medians_ms") or {}) != TAIL_CLIENTS:
            bad.append("netbench-compare: %s has %d clients' medians, want %d"
                       % (r["run"], len(r.get("client_medians_ms") or {}), TAIL_CLIENTS))
    if not p["compare_report"].exists() or \
            p["compare_report"].stat().st_mtime < p["compare"].stat().st_mtime:
        bad.append("netbench-compare: %s is older than %s "
                   "(make netbench-compare BC_PLOT_ONLY=1)" % (p["compare_report"], p["compare"]))
    return bad

LAT_COLS = ["num-clients", "throughput", "median-latency", "min-latency", "max-latency",
            "p99-latency"]

def eval_pay(lean4, out):
    rows = sorted(sweep_rows(lean4), key=lambda r: (int(r["clients"]), int(r["trial"])))
    with open(out / "eval-pay.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(LAT_COLS + ["trial"])
        for r in rows:
            w.writerow([r["clients"], r["throughput_ops"], r["lat_p50_ms"], r["lat_min_ms"],
                        r["lat_max_ms"], r["lat_p99_ms"], r["trial"]])
    return len(rows)

def eval_compare(lean4, out):
    rows = compare_rows(lean4)
    sysname, setname = dict(EV_SYSTEMS), dict(EV_SETTINGS)
    rows = [r for r in rows if r["system"] in sysname and r["setting"] in setname]
    order = {s: i for i, (s, _) in enumerate(EV_SYSTEMS)}
    rows.sort(key=lambda r: (order[r["system"]], r["setting"] != "0/0", r["clients"], r["trial"]))
    with open(out / "eval-compare.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["protocol", "workload"] + LAT_COLS + ["trial"])
        for r in rows:
            w.writerow([sysname[r["system"]], setname[r["setting"]], r["clients"],
                        "%.1f" % r["throughput"]]
                       + ["%.3f" % r[k] for k in ("lat_p50_ms", "lat_min_ms", "lat_max_ms",
                                                  "lat_p99_ms")]
                       + [r["trial"]])
    n = 0
    with open(out / "eval-tail.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["protocol", "median-latency", "trial", "client"])
        for r in rows:
            if (r["setting"], r["clients"]) != (TAIL_SETTING, TAIL_CLIENTS):
                continue
            for c, v in sorted(r["client_medians_ms"].items(), key=lambda kv: int(kv[0])):
                w.writerow([sysname[r["system"]], "%.3f" % v, r["trial"], c])
                n += 1
    return len(rows), n

def print_codebase(rows, lean_c):
    lean, c = lean_c
    print("codebase.csv:")
    print("  %-12s" % "" + "".join("%9s" % k for k in COLS))
    for name, n in rows:
        print("  %-12s" % name + "".join("%9d" % n[k] for k in COLS))
    print("runtime.csv: Lean %d, C %d" % (lean, c))

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--root", "--lean4", dest="root", required=True,
                   help="the repository's top level")
    p.add_argument("--out")
    p.add_argument("--check-only", action="store_true",
                   help="check that the benchmarks' results are current, and stop")
    p.add_argument("--codebase-only", action="store_true",
                   help="codebase.csv and runtime.csv alone (Figure 10): no "
                   "benchmark results needed")
    a = p.parse_args()
    lean4 = pathlib.Path(a.root).resolve()
    if a.codebase_only:
        if not a.out:
            p.error("--out is needed with --codebase-only")
        out = pathlib.Path(a.out)
        out.mkdir(parents=True, exist_ok=True)
        print_codebase(*codebase(lean4, out))
        return
    bad = check(lean4)
    if bad:
        for b in bad:
            print("data: " + b, file=sys.stderr)
        sys.exit(1)
    if a.check_only:
        print("data: netbench and netbench-compare results are current")
        return
    if not a.out:
        p.error("--out is needed without --check-only")
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    print_codebase(*codebase(lean4, out))
    print("eval-pay.csv: %d trials" % eval_pay(lean4, out))
    nr, nt = eval_compare(lean4, out)
    print("eval-compare.csv: %d trials; eval-tail.csv: %d clients' medians" % (nr, nt))

if __name__ == "__main__":
    main()
