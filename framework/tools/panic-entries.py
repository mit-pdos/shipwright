#!/usr/bin/env python3

import argparse
import os
import re
import subprocess
import sys

ENTRY = ["lean_panic_fn", "lean_panic_fn_borrowed", "lean_panic",
         "lean_array_get_panic", "lean_array_set_panic"]

HEADER = re.compile(r"^[0-9a-f]+ <(.+)>:$")
CALL = re.compile(r"\s(?:call|jmp|j[a-z]{1,3})q?\s+[0-9a-f]+ <([^>+]+)(\+0x[0-9a-f]+)?>")

def disassembly_graph(paths):
    graph = {}
    for path in paths:
        proc = subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", path],
                                stdout=subprocess.PIPE, text=True,
                                errors="replace")
        fn = None
        for line in proc.stdout:
            m = HEADER.match(line)
            if m:
                fn = m.group(1)
                if fn.endswith("@plt"):
                    fn = None
                else:
                    graph.setdefault(fn, set())
                continue
            if fn is None:
                continue
            m = CALL.search(line)
            if m:
                tgt = m.group(1)
                if tgt.endswith("@plt"):
                    tgt = tgt[:-4]
                if "@" in tgt:
                    tgt = tgt.split("@")[0]
                if tgt != fn:
                    graph[fn].add(tgt)
        if proc.wait() != 0:
            sys.exit(f"objdump {path} failed")
    return graph

CUT_PREFIX = ("_ZN4lean12task_manager",)
CUT = {"lean_dec_ref_cold"}
SINK_PREFIX = ("_ZN4leanL15lean_panic_impl",)

def cut(f):
    return f in CUT or f.startswith(CUT_PREFIX)

def reaching(graph, entries):
    entries = set(entries) | {f for f in graph if f.startswith(SINK_PREFIX)}
    rev = {}
    for f, cs in graph.items():
        if f in entries or cut(f):
            continue
        for c in cs:
            rev.setdefault(c, set()).add(f)
    seen = set(entries)
    work = list(entries)
    while work:
        c = work.pop()
        for f in rev.get(c, ()):
            if f not in seen:
                seen.add(f)
                work.append(f)
    return seen

INLINE = re.compile(
    r"static\s+inline\s+[^;{()]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{")
IDENT = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(")

def header_inlines(path):
    src = open(path).read()
    out = {}
    for m in INLINE.finditer(src):
        i = m.end()
        depth = 1
        while depth and i < len(src):
            if src[i] == "{":
                depth += 1
            elif src[i] == "}":
                depth -= 1
            i += 1
        out[m.group(1)] = set(IDENT.findall(src[m.end():i]))
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain")
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--out", default=os.path.join(here, "panic-entries.txt"))
    ap.add_argument("--graph")
    a = ap.parse_args()
    tc = a.toolchain
    if not tc:
        lean = subprocess.run(["elan", "which", "lean"], capture_output=True,
                              text=True, check=True).stdout.strip()
        tc = os.path.dirname(os.path.dirname(os.path.realpath(lean)))
    libdir = os.path.join(tc, "lib", "lean")
    libs = sorted(os.path.join(libdir, f) for f in os.listdir(libdir)
                  if re.fullmatch(r"libleanshared(_\d+)?\.so", f))
    if not libs:
        sys.exit(f"no libleanshared*.so in {libdir}")
    version = subprocess.run([os.path.join(tc, "bin", "lean"), "--version"],
                             capture_output=True, text=True,
                             check=True).stdout.strip()
    graph = disassembly_graph(libs)
    missing = [e for e in ENTRY if e not in graph]
    if missing:
        sys.exit(f"entry points not in the libraries: {missing}")
    lib = reaching(graph, ENTRY)
    inl = header_inlines(os.path.join(tc, "include", "lean", "lean.h"))
    bad_inline = set()
    changed = True
    while changed:
        changed = False
        for f, calls in inl.items():
            if f not in bad_inline and calls & (lib | bad_inline):
                bad_inline.add(f)
                changed = True
    names = sorted(n for n in lib | bad_inline
                   if not n.startswith(("l_", "_init_l_", "initialize_"))
                   and not n.startswith(SINK_PREFIX))
    hand = ["lean_panic_fn", "lean_panic_fn_borrowed", "lean_array_get_panic",
            "lean_array_set_panic", "lean_array_get", "lean_array_get_borrowed",
            "lean_array_set", "lean_string_utf8_get_bang",
            "lean_option_get_or_block", "lean_substring_all", "lean_panic"]
    print(f"of the earlier hand-written list, not derived: "
          f"{[h for h in hand if h not in names]}")
    with open(a.out, "w") as f:
        f.write(f"# toolchain: {os.path.basename(tc)}\n")
        f.write(f"# lean --version: {version}\n")
        f.write(f"# the C functions that can reach {', '.join(ENTRY)}: "
                f"{len(lib & set(names))} of {', '.join(os.path.basename(l) for l in libs)} "
                f"(direct calls and tail jumps), {len(bad_inline)} static "
                f"inline functions of lean.h; made by tools/panic-entries.py\n")
        for n in names:
            f.write(n + "\n")
    if a.graph:
        with open(a.graph, "w") as f:
            for c, cs in graph.items():
                for d in sorted(cs):
                    f.write(f"{c} {d}\n")
    print(f"{len(names)} panicking C functions ({len(bad_inline)} inline in "
          f"lean.h) -> {a.out}")

if __name__ == "__main__":
    main()
