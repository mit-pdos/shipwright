#!/usr/bin/env python3
'Profile calibration: perf profiles of the replicas in a short run, and a'

import argparse
import collections
import gzip
import hashlib
import json
import os
import pathlib
import shlex
import subprocess
import sys
import tempfile

PERF_PREP = (
    "command -v perf >/dev/null 2>&1 || sudo -n dnf install -y -q perf "
    ">/dev/null 2>&1 || sudo -n yum install -y -q perf >/dev/null 2>&1; "
    "[ \"$(cat /proc/sys/kernel/perf_event_paranoid)\" -le 1 ] || "
    "sudo -n sysctl -q -w kernel.perf_event_paranoid=1 >/dev/null 2>&1; "
    "echo \"perf=$(perf --version 2>/dev/null | awk '{print $3}') "
    "paranoid=$(cat /proc/sys/kernel/perf_event_paranoid)\"")

PERF_ROOT = "netbench-perf"

PROC_PATTERN = "^[^ ]*/lib/ld[^ ]* --library-path [^ ]* [^ ]*/server --id %d( |$)"

def perf_dir(run):
    return "%s/%s" % (PERF_ROOT, run)

def perf_start_cmd(run, node, delay, seconds, freq, pattern=PROC_PATTERN):
    pat = pattern % node
    body = (
        "p=; for i in $(seq 600); do "
        "p=$(pgrep -f %s | head -1); [ -n \"$p\" ] && break; sleep 0.5; done; "
        "if [ -z \"$p\" ]; then echo 'no process'; echo 'exit 99'; exit; fi; "
        "echo $p > perf.pid; "
        "tr '\\0' '\\n' < /proc/$p/cmdline | awk '/\\/server$/ {print; exit}' "
        "| xargs -r readlink -f > perf.exe; "
        "sleep %s; "
        "perf record -F %d -g -p $p -o perf.data -- sleep %s 2>&1; "
        "echo \"exit $?\""
        % (shlex.quote(pat), delay, freq, seconds))
    d = perf_dir(run)
    return ("mkdir -p %s && cd %s && rm -f perf.* && "
            "setsid -f bash -c %s > perf.log 2>&1 < /dev/null"
            % (d, d, shlex.quote(body)))

def perf_wait_cmd(run, timeout=90):
    d = perf_dir(run)
    return ("cd %s 2>/dev/null || exit 0; for i in $(seq %d); do "
            "grep -q '^exit ' perf.log 2>/dev/null && break; sleep 1; done; "
            "cat perf.log; echo \"exe=$(cat perf.exe 2>/dev/null)\""
            % (d, timeout))

def perf_fetch_cmd(run):
    return "cd %s && test -s perf.data && gzip -c perf.data" % perf_dir(run)

def perf_clean_cmd(run):
    return "rm -rf %s" % perf_dir(run)

KERNEL = 0xffff800000000000

def parse_perf_script(lines):
    chain, comm = [], "?"
    for line in lines:
        if line.startswith("\t") or line.startswith("    "):
            parts = line.strip().split(None, 1)
            if not parts:
                continue
            try:
                ip = int(parts[0], 16)
            except ValueError:
                continue
            sym = parts[1].strip() if len(parts) > 1 else "[unknown]"
            sym = sym.split(" (", 1)[0].split("+0x", 1)[0]
            chain.append((ip, sym))
        elif not line.strip():
            if chain:
                yield comm, chain
            chain = []
        else:
            if chain:
                yield comm, chain
            chain = []
            parts = line.split()
            comm = " ".join(parts[:-2]) if len(parts) > 2 else (parts[0] if parts else "?")
    if chain:
        yield comm, chain

def fold(lines):
    c = collections.Counter()
    for comm, chain in parse_perf_script(lines):
        frames = ["[thread:%s]" % comm.replace(";", ",").replace(" ", "_")]
        frames += ["[kernel]" if ip >= KERNEL else s for ip, s in reversed(chain)]
        c[";".join(frames)] += 1
    return c

def write_folded(counter, out):
    with gzip.open(out, "wt") as f:
        for stack, n in sorted(counter.items(), key=lambda kv: -kv[1]):
            f.write("%s %d\n" % (stack, n))

def read_folded(path):
    op = gzip.open if str(path).endswith(".gz") else open
    c = collections.Counter()
    with op(path, "rt") as f:
        for line in f:
            stack, _, n = line.rstrip("\n").rpartition(" ")
            if stack and n.isdigit():
                c[stack] += int(n)
    return c

def perf_script_argv(data, symfs=None):
    argv = ["perf", "script", "-i", str(data), "-F", "comm,tid,event,ip,sym",
            "--no-demangle", "--no-inline"]
    if symfs:
        argv += ["--symfs", str(symfs)]
    return argv

def fold_perf_data(data, binary, out, remote_exe=None):
    with tempfile.TemporaryDirectory(prefix="perfcalib-") as tmp:
        tmp = pathlib.Path(tmp)
        if str(data).endswith(".gz"):
            raw = tmp / "perf.data"
            with gzip.open(data, "rb") as src, open(raw, "wb") as dst:
                while True:
                    b = src.read(1 << 20)
                    if not b:
                        break
                    dst.write(b)
            data = raw
        symfs = None
        if remote_exe and os.path.abspath(remote_exe) != os.path.abspath(binary):
            symfs = tmp / "symfs"
            dst = symfs / remote_exe.lstrip("/")
            dst.parent.mkdir(parents=True)
            os.symlink(os.path.abspath(binary), dst)
        proc = subprocess.Popen(perf_script_argv(data, symfs),
                                stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, text=True,
                                errors="replace")
        with proc.stdout:
            c = fold(proc.stdout)
        if proc.wait():
            raise RuntimeError("perf script -i %s: exit %d" % (data, proc.returncode))
    write_folded(c, out)
    return sum(c.values())

def text_symbols(binary):
    out = subprocess.run(["nm", "-S", "--defined-only", str(binary)],
                         stdout=subprocess.PIPE, check=True, text=True).stdout
    syms = {}
    for line in out.splitlines():
        p = line.split()
        if len(p) == 4 and p[2] in "tTwW":
            syms.setdefault(p[3], (int(p[0], 16), int(p[1], 16)))
        elif len(p) == 3 and p[1] in "tTwW":
            syms.setdefault(p[2], (int(p[0], 16), 0))
    return syms

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

STARTUP = ("initialize_", "_dl_")

def weigh(counter, syms):
    selfc, incl = collections.Counter(), collections.Counter()
    threads = collections.Counter()
    n = 0
    for stack, k in counter.items():
        frames = stack.split(";")
        if any(f.startswith(STARTUP) for f in frames):
            continue
        n += k
        if frames[0].startswith("[thread:"):
            threads[frames[0][8:-1]] += k
            frames = frames[1:]
        user = [f for f in frames if f != "[kernel]"]
        if user and user[-1] in syms:
            selfc[user[-1]] += k
        for f in set(user):
            if f in syms:
                incl[f] += k
    return n, selfc, incl, threads

def make_order(inputs, binary, top=40, weights=None):
    weights = weights or {}
    syms = text_symbols(binary)
    wself, wincl = collections.Counter(), collections.Counter()
    per = {}
    for label, counter in inputs:
        n, selfc, incl, threads = weigh(counter, syms)
        per[label] = {"samples": n, "samples_self_in_binary": sum(selfc.values()),
                      "symbols_self": len(selfc), "symbols_in_chains": len(incl),
                      "threads": dict(threads.most_common()), "_self": selfc}
        w = weights.get(label, 1.0)
        per[label]["weight"] = round(w, 5)
        if not n:
            continue
        for s, k in selfc.items():
            wself[s] += w * k / n
        for s, k in incl.items():
            wincl[s] += w * k / n
    hot = [s for s, _ in sorted(wself.items(), key=lambda kv: (-kv[1], kv[0]))]
    seen = set(hot)
    cold = [s for s, _ in sorted(wincl.items(), key=lambda kv: (-kv[1], kv[0]))
            if s not in seen]
    order = hot + cold
    k = sum(weights.get(lab, 1.0) for lab, _ in inputs) or 1
    topl = []
    for s in hot[:top]:
        topl.append({"symbol": s, "self_share": round(wself[s] / k, 5),
                     "incl_share": round(wincl[s] / k, 5),
                     "size": syms[s][1],
                     "self_samples": {lab: per[lab]["_self"].get(s, 0) for lab in per}})
    for lab in per:
        del per[lab]["_self"]
    hot_bytes = sum(syms[s][1] for s in hot)
    summary = {
        "binary": str(binary), "binary_sha256": sha256(binary),
        "inputs": per, "symbols_ordered": len(order),
        "symbols_by_self": len(hot), "symbols_by_chain_only": len(cold),
        "bytes_by_self": hot_bytes,
        "bytes_ordered": sum(syms[s][1] for s in order),
        "weighting": "each input normalized to its own samples, times its "
                     "weight (inputs.*.weight), summed; "
                     "self (leaf, kernel frames skipped) first, then chain-only "
                     "symbols by inclusive weight; initialize_*/_dl_* stacks "
                     "left out",
        "top": topl,
    }
    return order, summary

def contiguity(binary, order, top=None):
    syms = text_symbols(binary)
    sel = order[:top] if top else order
    a = [syms[s] for s in sel if s in syms]
    if not a:
        return {"found": 0, "of": len(sel)}
    lo = min(x[0] for x in a)
    hi = max(x[0] + x[1] for x in a)
    size = sum(x[1] for x in a)
    pages = set()
    for x0, sz in a:
        pages.update(range(x0 >> 12, ((x0 + max(sz, 1) - 1) >> 12) + 1))
    addrs = [x[0] for x in a]
    inversions = sum(1 for i in range(1, len(addrs)) if addrs[i] < addrs[i - 1])
    return {"found": len(a), "of": len(sel), "span_kib": round((hi - lo) / 1024, 1),
            "size_kib": round(size / 1024, 1), "pages_4k": len(pages),
            "min_pages_4k": -(-size // 4096), "out_of_order": inversions,
            "first_addr": hex(lo)}

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fold")
    f.add_argument("data")
    f.add_argument("--binary", required=True)
    f.add_argument("--remote-exe")
    f.add_argument("--out", required=True)
    ft = sub.add_parser("fold-text")
    ft.add_argument("text")
    ft.add_argument("--out", required=True)
    o = sub.add_parser("order")
    o.add_argument("--binary", required=True)
    o.add_argument("--out", required=True)
    o.add_argument("--summary", required=True)
    o.add_argument("--top", type=int, default=40)
    o.add_argument("inputs", nargs="+", metavar="LABEL=FOLDED")
    c = sub.add_parser("contig")
    c.add_argument("--binary", required=True)
    c.add_argument("--order", required=True)
    c.add_argument("--top", type=int, nargs="*", default=[50, 200, 1000, 0])
    a = p.parse_args()
    if a.cmd == "fold":
        n = fold_perf_data(a.data, a.binary, a.out, a.remote_exe)
        print("%s: %d samples" % (a.out, n))
    elif a.cmd == "fold-text":
        op = gzip.open if a.text.endswith(".gz") else open
        with op(a.text, "rt", errors="replace") as fh:
            c = fold(fh)
        write_folded(c, a.out)
        print("%s: %d samples" % (a.out, sum(c.values())))
    elif a.cmd == "order":
        inputs = []
        for spec in a.inputs:
            label, _, path = spec.rpartition("=")
            inputs.append((label or path, read_folded(path)))
        order, summary = make_order(inputs, a.binary, a.top)
        pathlib.Path(a.out).write_text("".join(s + "\n" for s in order))
        summary["order_file"] = a.out
        summary["order_sha256"] = sha256(a.out)
        pathlib.Path(a.summary).write_text(json.dumps(summary, indent=1) + "\n")
        print("%s: %d symbols (%d by self samples), sha256 %s"
              % (a.out, len(order), summary["symbols_by_self"],
                 summary["order_sha256"][:16]))
        for lab, v in summary["inputs"].items():
            print("  %s: %d samples, %d with a leaf in the binary"
                  % (lab, v["samples"], v["samples_self_in_binary"]))
    elif a.cmd == "contig":
        order = [l.strip() for l in open(a.order) if l.strip()]
        for t in a.top:
            r = contiguity(a.binary, order, t or None)
            print("top %s: %s" % (t or "all", json.dumps(r)))
    return 0

if __name__ == "__main__":
    sys.exit(main())
