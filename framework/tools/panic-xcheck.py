#!/usr/bin/env python3

import argparse
import collections
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util

_spec = importlib.util.spec_from_file_location(
    "panic_entries", os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                  "panic-entries.py"))
pe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pe)

import subprocess

HEADER = re.compile(r"^[0-9a-f]+ <(.+)>:$")
CALL = re.compile(
    r"\s(?:call|jmp|j[a-z]{1,3})q?\s+[0-9a-f]+ <([^>+]+)(\+0x[0-9a-f]+)?>")
INDIRECT_CALL = re.compile(r"\scallq?\s+\*")

def base(sym):
    sym = sym.split("@")[0]
    return sym.split(".")[0] if not sym.startswith(".") else sym

def graph_of(binary):
    graph = collections.defaultdict(set)
    indirect = collections.Counter()
    proc = subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", binary],
                            stdout=subprocess.PIPE, text=True, errors="replace")
    fn = None
    for line in proc.stdout:
        m = HEADER.match(line)
        if m:
            fn = base(m.group(1))
            graph[fn]
            continue
        if fn is None:
            continue
        m = CALL.search(line)
        if m:
            tgt = base(m.group(1))
            if tgt != fn:
                graph[fn].add(tgt)
            if tgt.startswith("lean_apply_"):
                indirect[fn] += 1
        elif INDIRECT_CALL.search(line):
            indirect[fn] += 1
    if proc.wait() != 0:
        sys.exit(f"objdump {binary} failed")
    return graph, indirect

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", required=True)
    ap.add_argument("--symbols", required=True)
    ap.add_argument("--out")
    ap.add_argument("--gate", action="store_true")
    a = ap.parse_args()

    kinds = {}
    names = {}
    for line in open(a.symbols):
        if line.startswith("#") or not line.strip():
            continue
        kind, sym, boxed, name = line.split(None, 3)
        for s in (sym, boxed):
            kinds[s] = kind
            names[s] = name.strip()
    graph, indirect = graph_of(a.binary)

    sinks = set(pe.ENTRY) | {f for f in graph if f.startswith(pe.SINK_PREFIX)}
    missing = [e for e in pe.ENTRY if e not in graph]
    if missing:
        sys.exit(f"{a.binary}: no {missing}: not a Lean executable?")

    def cut(f):
        return kinds.get(f) == "out" or pe.cut(f)

    rev = collections.defaultdict(set)
    for f, cs in graph.items():
        if f in sinks or cut(f):
            continue
        for c in cs:
            rev[c].add(f)
    nxt = {}
    reach = set(sinks)
    work = collections.deque(sinks)
    while work:
        c = work.popleft()
        for f in rev[c]:
            if f not in reach:
                reach.add(f)
                nxt[f] = c
                work.append(f)

    seeds = {s for s, k in kinds.items() if k in ("in", "in-unreached")}
    in_syms = {s for s, k in kinds.items() if k == "in"}
    present_all = sorted(s for s in seeds if s in graph)
    present = sorted(s for s in in_syms if s in graph)
    in_names = {names[s] for s in in_syms}
    present_names = {names[s] for s in present}
    bad = [s for s in present_all if s in reach]
    ind = sorted(s for s in present_all if indirect[s])

    lines = []
    summary = (f"panic xcheck {os.path.basename(a.binary)}: {len(bad)} in-scope "
               f"functions with a direct-call path to a panic; "
               f"{len(present_names)} of the {len(in_names)} in-scope IR "
               f"declarations the roots reach have a symbol in the binary "
               f"({len(present_all)} in-scope symbols in all); {len(ind)} of "
               f"them make indirect calls or closure calls ({sum(indirect[s] for s in ind)} "
               f"call sites; their targets are the IR gate's)")
    lines.append(summary)
    lines.append("")
    lines.append("== paths (in-scope symbol -> ... -> panic)")
    for s in bad:
        p = [s]
        while p[-1] in nxt:
            p.append(nxt[p[-1]])
        lines.append(f"{names[s]}\n  " + " -> ".join(p))
    lines.append("")
    lines.append("== in-scope functions with indirect calls")
    for s in ind:
        lines.append(f"  {indirect[s]:4d}  {s}")
    lines.append("")
    lines.append("== in-scope IR declarations with no symbol (inlined or not "
                 "linked)")
    for n in sorted(in_names - present_names):
        lines.append(f"  {n}")
    txt = "\n".join(lines) + "\n"
    if a.out:
        with open(a.out, "w") as f:
            f.write(txt)
    print(summary)
    if a.gate and bad:
        print(f"panic xcheck: FAILED (see {a.out or 'the paths above'})",
              file=sys.stderr)
        if not a.out:
            print(txt, file=sys.stderr)
        sys.exit(1)

if __name__ == "__main__":
    main()
