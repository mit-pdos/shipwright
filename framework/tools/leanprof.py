#!/usr/bin/env python3

'The compute and memory profiler of the Lean server, over perf.'

import argparse
import collections
import csv
import os
import pathlib
import re
import shutil
import subprocess
import sys

def demangle(sym):
    pkg = None
    for prefix, name in (("lp_livebft_", "lib4"), ("lp_framework_", "lib4"),
                         ("lp_mathlib_", "mathlib"),
                         ("lp_batteries_", "batteries"), ("lp_", "pkg"),
                         ("l_", "lean")):
        if sym.startswith(prefix):
            pkg = name
            body = sym[len(prefix):]
            break
    else:
        return sym, None
    body = re.split(r"___(?:at|redArg|boxed|lam|closed|elam|spec|jp|override)"
                    r"(?:_|$)|_spec__\d", body)[0]
    body = re.sub(r"_closed__\d+(_value)?$", "", body)
    out, i, n = [], 0, len(body)
    while i < n:
        c = body[i]
        if c != "_":
            out.append(c)
            i += 1
            continue
        if body.startswith("__", i):
            out.append("_")
            i += 2
            continue
        m = re.match(r"_x([0-9a-f]{2})", body[i:])
        if m:
            out.append(chr(int(m.group(1), 16)))
            i += 4
            continue
        m = re.match(r"_u([0-9a-f]{4})", body[i:])
        if m:
            out.append(chr(int(m.group(1), 16)))
            i += 6
            continue
        m = re.match(r"_U([0-9a-f]{8})", body[i:])
        if m:
            out.append(chr(int(m.group(1), 16)))
            i += 10
            continue
        out.append(".")
        i += 1
    name = "".join(out).strip(".")
    name = re.sub(r"\._private\.[^.]*(\.[^.]*)*?\.0\.", ".", name)
    return name, pkg

def module_of(name):
    parts = name.split(".")
    if len(parts) > 2 and parts[0] in ("Dafny", "Server"):
        return ".".join(parts[:2])
    return parts[0] if len(parts) > 1 else name

ALLOC = re.compile(r"^(mi_|_mi_|lean_alloc|lean_mk_|lean_copy_expand|lean_array_push"
                   r"|lean_ensure|lean_inc_heartbeat)")
FREE = re.compile(r"^(lean_dec_ref|lean_del|lean_free|mi_free|lean::lean_del|lean_mark_|"
                  r"lean::deactivate|cfree|__free|free$)")
CRYPTO = re.compile(r"^(fe_|ge_|x25519|ossl_|sha3|SHA3|sha512|SHA512|KECCAK|Keccak|__Keccak|EVP_|"
                    r"ED25519|sc_|slide|cmov|livebft_sha3|livebft_sha512|livebft_ed25519|"
                    r"WPACKET|CRYPTO_|OPENSSL|ERR_|BN_|bn_|OSSL_|"
                    r"lb_|ge25519|curve25519|sc25519|ed25519|contract256|expand256|"
                    r"mul256|barrett_|reduce256|add256|sub256)")

PROFILER = re.compile(r"^(livebft_footprint|stack_push|seen_add|ptr_hash|"
                      r"lp_livebft_Server_Prof_|lp_framework_Server_Prof_)")

def is_server(sym):
    return sym.startswith("lp_livebft_Server_") or sym.startswith("lp_framework_Server_")

def category(sym, dso):
    if dso and "kernel" in dso:
        return "kernel"
    if PROFILER.match(sym):
        return "the profiler (Server/Prof)"
    if FREE.match(sym):
        return "free (reference counts)"
    if ALLOC.match(sym):
        return "allocation"
    if CRYPTO.match(sym) or (dso and "libcrypto" in dso):
        return "crypto (ed25519, SHA3)"
    _, pkg = demangle(sym)
    if pkg == "lib4":
        if is_server(sym):
            return "server (Server/)"
        return "Lib4 (the protocol)"
    if pkg in ("lean", "mathlib", "batteries", "pkg"):
        return "Lean core and Mathlib"
    if sym.startswith("lean_") or sym.startswith("lean::"):
        return "Lean runtime"
    if dso and ("libc" in dso or "ld-linux" in dso or "libpthread" in dso):
        return "libc"
    return "other"

RUNTIME = "runtime (task manager, libuv)"

def role(name):
    if name is None:
        return RUNTIME
    if name.startswith("sender"):
        return "sender"
    return name

def perf_binary():
    return shutil.which("perf")

def record_argv(data_path, freq):
    event = "cycles"
    try:
        with open("/proc/sys/kernel/perf_event_paranoid") as f:
            if int(f.read().strip()) > 1:
                event = "cycles:u"
    except (OSError, ValueError):
        pass
    return [perf_binary(), "record", "-q", "-F", str(freq), "-g", "-e", event,
            "-o", str(data_path), "--"]

HEADER = re.compile(r"^\s*(\S.*?)\s+(\d+)\s*$")
FRAME = re.compile(r"^\s+([0-9a-f]+)\s+(.*?)\s+\((.*)\)\s*$")
RENAMED = re.compile(r"PERF_RECORD_COMM: (.*):(\d+)/(\d+)")

def samples(data_path):

    proc = subprocess.Popen(
        [perf_binary(), "script", "-i", str(data_path), "-F", "comm,tid,ip,sym,dso",
         "--no-inline", "--show-task-events"],
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors="replace")
    named = {}
    comm, frames = None, []
    for line in proc.stdout:
        if "PERF_RECORD_" in line:
            m = RENAMED.search(line)
            if m and "exec" not in line.split("PERF_RECORD_COMM")[1][:6]:
                named[m.group(3)] = m.group(1)
            continue
        if not line.strip():
            if comm is not None:
                yield comm, frames
            comm, frames = None, []
            continue
        if comm is None:
            m = HEADER.match(line)
            comm = role(named.get(m.group(2))) if m else RUNTIME
            continue
        m = FRAME.match(line)
        if not m:
            continue
        sym = m.group(2)
        sym = re.sub(r"\+0x[0-9a-f]+$", "", sym)
        frames.append((sym, m.group(3)))
    if comm is not None:
        yield comm, frames
    proc.wait()

def useful(sym):
    return sym and sym != "[unknown]" and not sym.startswith("0x")

class NodeProfile:

    def __init__(self, data_path):
        self.path = data_path
        self.total = 0
        self.threads = collections.Counter()
        self.proto = 0
        self.what = collections.Counter()
        self.self_ = collections.Counter()
        self.incl = collections.Counter()
        self.incl_mod = collections.Counter()
        self.charged = collections.Counter()
        self.folded = collections.Counter()
        for comm, frames in samples(data_path):
            self.total += 1
            self.threads[comm] += 1
            if comm != "protocol":
                continue
            self.proto += 1
            if frames:
                sym, dso = frames[0]
                self.what[category(sym, dso)] += 1
                name, pkg = demangle(sym)
                self.self_[name if pkg else sym] += 1
            for sym, dso in frames:
                name, pkg = demangle(sym)
                if pkg == "lib4" and not is_server(sym):
                    self.charged[name] += 1
                    break
            else:
                self.charged["(no Lib4 frame: " + category(*frames[0]) + ")"
                             if frames else "(no frames)"] += 1
            seen, seen_mod = set(), set()
            path = []
            for sym, dso in frames:
                if not useful(sym):
                    continue
                name, pkg = demangle(sym)
                if pkg == "lib4":
                    if name not in seen:
                        seen.add(name)
                        self.incl[name] += 1
                    mod = module_of(name)
                    if mod not in seen_mod:
                        seen_mod.add(mod)
                        self.incl_mod[mod] += 1
                path.append(name if pkg else sym)
            path.reverse()
            for k, frame in enumerate(path):
                if frame.startswith("Server.Main.loop"):
                    path = path[k:]
                    break
            squashed = []
            for frame in path:
                if not squashed or squashed[-1] != frame:
                    squashed.append(frame)
            if squashed:
                self.folded[";".join(f.replace(";", ":") for f in squashed)] += 1

    def share(self, n, of=None):
        of = self.total if of is None else of
        return 100.0 * n / of if of else 0.0

def read_csv(path):
    try:
        with open(path, newline="") as f:
            return list(csv.DictReader(f))
    except OSError:
        return []

def num(x, default=0.0):
    try:
        return float(x)
    except (TypeError, ValueError):
        return default

def step_table(rundir):
    kinds = collections.OrderedDict()
    nodes = 0
    for path in sorted(pathlib.Path(rundir).glob("node*.prof")):
        rows = read_csv(path)
        if not rows:
            continue
        nodes += 1
        for r in rows:
            k = kinds.setdefault(r["kind"], collections.Counter())
            for col in ("steps", "wall_ms", "cpu_ms", "allocs", "txs"):
                k[col] += num(r[col])
            k["wall_max_us"] = max(k["wall_max_us"], num(r["wall_max_us"]))
            k["p99"] = max(k["p99"], num(r["wall_p99_us"]))
    return nodes, kinds

def heap_series(rundir):
    out = {}
    for path in sorted(pathlib.Path(rundir).glob("heap*.prof")):
        rows = read_csv(path)
        if rows:
            out[int(re.sub(r"\D", "", path.stem) or 0)] = rows
    return out

def committed_in(rundir):
    total = 0
    for path in pathlib.Path(rundir).glob("node*.dat"):
        try:
            total += sum(1 for line in path.read_text().splitlines() if line.strip())
        except OSError:
            pass
    return total

def table(rows, header):
    widths = [max(len(str(r[i])) for r in rows + [header]) for i in range(len(header))]
    def fmt(r):
        return "  " + "  ".join(
            str(c).ljust(w) if i == 0 else str(c).rjust(w)
            for i, (c, w) in enumerate(zip(r, widths)))
    return "\n".join([fmt(header)] + [fmt(r) for r in rows])

def report_run(rundir, top=25, write=True):
    rundir = pathlib.Path(rundir)
    out = []
    committed = committed_in(rundir)
    row = {"run": rundir.name, "committed": committed}

    nodes, kinds = step_table(rundir)
    if kinds:
        steps = sum(k["steps"] for k in kinds.values())
        cpu = sum(k["cpu_ms"] for k in kinds.values())
        allocs = sum(k["allocs"] for k in kinds.values())
        out.append("%s: the protocol's steps, %d nodes' node<i>.prof summed (%d committed)"
                   % (rundir.name, nodes, committed))
        rows = []
        for kind, k in sorted(kinds.items(), key=lambda kv: -kv[1]["cpu_ms"]):
            n = max(k["steps"], 1)
            rows.append([kind, "%d" % k["steps"], "%.0f" % k["cpu_ms"],
                         "%.1f" % (100 * k["cpu_ms"] / cpu if cpu else 0),
                         "%.0f" % (1000 * k["cpu_ms"] / n), "%.0f" % k["p99"],
                         "%.0f" % k["wall_max_us"], "%.0f" % (k["allocs"] / n),
                         "%.1f" % (k["steps"] / committed if committed else 0),
                         "%.2f" % (k["cpu_ms"] / committed if committed else 0)])
        rows.append(["all", "%d" % steps, "%.0f" % cpu, "100.0",
                     "%.0f" % (1000 * cpu / max(steps, 1)), "", "",
                     "%.0f" % (allocs / max(steps, 1)),
                     "%.1f" % (steps / committed if committed else 0),
                     "%.2f" % (cpu / committed if committed else 0)])
        out.append(table(rows, ["kind", "steps", "cpu ms", "cpu %", "us/step", "p99 us",
                                "max us", "allocs/step", "steps/op", "cpu ms/op"]))
        out.append("")
        row.update({"steps": int(steps), "proto_cpu_ms": "%.0f" % cpu,
                    "proto_cpu_ms_per_op": "%.2f" % (cpu / committed) if committed else "",
                    "allocs_per_op": "%.0f" % (allocs / committed) if committed else "",
                    "us_per_step": "%.0f" % (1000 * cpu / max(steps, 1))})

    heaps = heap_series(rundir)
    if heaps:
        out.append("%s: memory, from heap<i>.prof (first and last row a node; kB, objects)"
                   % rundir.name)
        rows = []
        parts = [c[:-len("_bytes")] for c in next(iter(heaps.values()))[0]
                 if c.endswith("_bytes") and c != "state_bytes"]
        peak_state = 0
        proc_cpu = 0.0
        for i, series in sorted(heaps.items()):
            walked = [r for r in series if r["state_objs"]] or series
            for label, r in (("first", walked[0]), ("last", walked[-1])):
                rows.append(["node%d %s" % (i, label), "%.1f" % (num(r["t_ms"]) / 1000),
                             r["rss_kb"], r["hwm_kb"], r["state_objs"],
                             "%.0f" % (num(r["state_bytes"]) / 1024)] +
                            ["%.0f" % (num(r.get(p + "_bytes")) / 1024) for p in parts] +
                            [r["steps"], r["committed"]])
            peak_state = max([peak_state] + [num(r["state_bytes"]) for r in series])
            proc_cpu += num(series[-1].get("proc_cpu_ms"))
        out.append(table(rows, ["node", "t s", "rss kB", "hwm kB", "state objs",
                                "state kB"] + ["%s kB" % p for p in parts] +
                         ["steps", "committed"]))
        out.append("")
        last = [s[-1] for s in heaps.values()]
        row.update({"rss_kb_mean": "%.0f" % (sum(num(r["rss_kb"]) for r in last) / len(last)),
                    "state_kb_max": "%.0f" % (peak_state / 1024),
                    "proc_cpu_ms": "%.0f" % proc_cpu,
                    "proc_cpu_ms_per_op": "%.2f" % (proc_cpu / committed) if committed else ""})
        if proc_cpu and kinds:
            row["proto_share"] = "%.1f" % (100 * cpu / proc_cpu)

    for data in sorted(rundir.glob("node*.perf.data")):
        node = re.sub(r"\D", "", data.name.split(".")[0])
        prof = NodeProfile(data)
        if not prof.total:
            out.append("%s: no samples" % data.name)
            continue
        out.append("%s node%s: %d samples, %d on the protocol thread (%.1f%%)"
                   % (rundir.name, node, prof.total, prof.proto, prof.share(prof.proto)))
        out.append("  threads:")
        out.append(table([[t, "%d" % n, "%.1f" % prof.share(n)]
                          for t, n in prof.threads.most_common()],
                         ["thread", "samples", "%"]))
        if prof.proto:
            out.append("  the protocol thread, by what the CPU was in:")
            out.append(table([[w, "%d" % n, "%.1f" % prof.share(n, prof.proto)]
                              for w, n in prof.what.most_common()],
                             ["code", "samples", "% of thread"]))
            out.append("  the protocol thread, inclusive, by Lib4 module:")
            out.append(table([[m, "%d" % n, "%.1f" % prof.share(n, prof.proto)]
                              for m, n in prof.incl_mod.most_common(top)],
                             ["module", "samples", "% of thread"]))
            out.append("  the protocol thread, inclusive, by Lib4 declaration:")
            out.append(table([[d, "%d" % n, "%.1f" % prof.share(n, prof.proto)]
                              for d, n in prof.incl.most_common(top)],
                             ["declaration", "samples", "% of thread"]))
            out.append("  the protocol thread, by the innermost Lib4 declaration on the stack "
                       "(its own code and the library, allocator and runtime it calls):")
            out.append(table([[d[:110], "%d" % n, "%.1f" % prof.share(n, prof.proto)]
                              for d, n in prof.charged.most_common(top)],
                             ["declaration", "samples", "% of thread"]))
            out.append("  the protocol thread, self:")
            out.append(table([[d[:110], "%d" % n, "%.1f" % prof.share(n, prof.proto)]
                              for d, n in prof.self_.most_common(top)],
                             ["function", "samples", "% of thread"]))
        out.append("")
        if write:
            with open(rundir / ("node%s.folded" % node), "w") as f:
                for stack, n in prof.folded.most_common():
                    f.write("%s %d\n" % (stack, n))
        if "perf_node" not in row:
            row.update({
                "perf_node": node, "perf_samples": prof.total,
                "perf_protocol_pct": "%.1f" % prof.share(prof.proto),
                "perf_runtime_pct": "%.1f" % prof.share(
                    prof.threads[RUNTIME]),
                "proto_lib4_pct": "%.1f" % prof.share(
                    prof.what["Lib4 (the protocol)"], prof.proto),
                "proto_alloc_free_pct": "%.1f" % prof.share(
                    prof.what["allocation"] + prof.what["free (reference counts)"], prof.proto),
                "proto_crypto_pct": "%.1f" % prof.share(
                    prof.what["crypto (ed25519, SHA3)"], prof.proto),
                "top_inclusive": "; ".join(
                    "%s %.0f%%" % (d, prof.share(n, prof.proto))
                    for d, n in [(d, n) for d, n in prof.incl.most_common()
                                 if not d.startswith("Server.")][:6]),
            })

    text = "\n".join(out) + "\n"
    if write and out:
        (rundir / "profile.txt").write_text(text)
    return text, row

COLUMNS = ["run", "committed", "steps", "us_per_step", "proto_cpu_ms", "proto_cpu_ms_per_op",
           "proc_cpu_ms", "proc_cpu_ms_per_op", "proto_share", "allocs_per_op",
           "rss_kb_mean", "state_kb_max", "perf_node", "perf_samples", "perf_protocol_pct",
           "perf_runtime_pct", "proto_lib4_pct", "proto_alloc_free_pct", "proto_crypto_pct",
           "top_inclusive"]

def report_sweep(outdir, top=25):
    outdir = pathlib.Path(outdir)
    rows, texts = [], []
    for rundir in sorted(p for p in outdir.iterdir() if p.is_dir()):
        if not any(rundir.glob("node*.prof")) and not any(rundir.glob("*.perf.data")):
            continue
        text, row = report_run(rundir, top=top)
        if len(row) > 2:
            rows.append(row)
            texts.append(text)
    if not rows:
        return ""
    with open(outdir / "profile.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=COLUMNS, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)
    head = ["the protocol's cost, run by run (profile.csv; each run's own profile.txt "
            "has the detail)", ""]
    t = table([[r["run"], r.get("committed", ""), r.get("us_per_step", ""),
                r.get("proto_cpu_ms_per_op", ""), r.get("proc_cpu_ms_per_op", ""),
                r.get("proto_share", ""), r.get("allocs_per_op", ""),
                r.get("state_kb_max", ""), r.get("perf_runtime_pct", "")] for r in rows],
              ["run", "ops", "us/step", "proto ms/op", "proc ms/op", "proto %",
               "allocs/op", "state kB", "runtime %"])
    text = "\n".join(head) + t + "\n\n" + "\n".join(texts)
    (outdir / "profile.txt").write_text(text)
    return text

def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("run", help="report one run directory")
    p.add_argument("rundir")
    p.add_argument("--top", type=int, default=25)
    p = sub.add_parser("sweep", help="report every run under a sweep's directory")
    p.add_argument("outdir")
    p.add_argument("--top", type=int, default=25)
    p = sub.add_parser("record", help="run argv under perf as localbench does")
    p.add_argument("--out", required=True, help="the perf.data to write")
    p.add_argument("--freq", type=int, default=499)
    p.add_argument("argv", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.cmd in ("run", "sweep", "record") and not perf_binary() and args.cmd == "record":
        sys.exit("leanprof: no perf on the PATH")
    if args.cmd == "run":
        sys.stdout.write(report_run(args.rundir, top=args.top)[0])
    elif args.cmd == "sweep":
        sys.stdout.write(report_sweep(args.outdir, top=args.top))
    else:
        argv = args.argv[1:] if args.argv[:1] == ["--"] else args.argv
        os.execv(perf_binary(), record_argv(args.out, args.freq) + argv)

if __name__ == "__main__":
    main()
