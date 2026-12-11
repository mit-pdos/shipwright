#!/usr/bin/python3

'Give every file of Lib4 and ../framework the narrowest imports that cover what it uses.'

import argparse
import os
import re
import sys

MACROS = {
    "obc_triv0": "Lib4.OptionalBroadcast.Invar",
    "obc_triv": "Lib4.OptionalBroadcast.Invar",
    "tomega": "Lib4.EpochVote.RemoveNetwork",
    "mcomega": "Lib4.Core.Measures",
    "bad_unab": "Lib4.ReplicatedLogService.Bad",
}

IMPORT = re.compile(r"^import (\S+)(.*)$")

OWN = ("Lib4", "Framework")
OWN_IMPORT = tuple("import " + o for o in OWN)

SRCS = (".", "../framework")

def source(m):
    rel = m.replace(".", "/") + ".lean"
    for d in SRCS:
        p = os.path.join(d, rel) if d != "." else rel
        if os.path.exists(p):
            return p
    return rel

def read_map(path):
    out = {}
    for line in open(path):
        name, _, rest = line.rstrip("\n").partition(": ")
        out[name.rstrip(":")] = rest.split()
    return out

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("uses")
    ap.add_argument("graph")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()

    uses = {m: [w.split("|") for w in ws] for m, ws in read_map(args.uses).items()}
    graph = read_map(args.graph)
    mods = [m for m in uses if os.path.exists(source(m))]

    closure = {}

    def close(m, g):
        if m not in closure:
            closure[m] = set()
            for d in g(m):
                closure[m] |= {d} | close(d, g)
        return closure[m]

    old = {m: close(m, lambda x: graph.get(x, [])) for m in graph}

    order, seen = [], set()

    def visit(m):
        if m not in seen:
            seen.add(m)
            for d in graph.get(m, []):
                if d in uses:
                    visit(d)
            order.append(m)

    for m in mods:
        visit(m)

    new_imports, new_clo, changed = {}, {}, []

    def clo_of(d):
        return new_clo[d] if d in new_clo else old.get(d, set())
    for m in order:
        lines = open(source(m)).read().split("\n")
        imps = [IMPORT.match(l) for l in lines if IMPORT.match(l)]
        lib4 = [i.group(1) for i in imps if i.group(1).startswith(OWN)]
        kept = [i.group(1) for i in imps if i.group(1).startswith(OWN) and "keep" in i.group(2)]
        other = [i.group(1) for i in imps if not i.group(1).startswith(OWN)]
        visible = old[m]
        need = set()
        for cands in uses[m]:
            ok = [c for c in cands if c == m or c in visible]
            if not ok:
                print(f"warning: {m}: cannot place {cands}", file=sys.stderr)
            elif ok[0] != m:
                need.add(ok[0])
        text = open(source(m)).read()
        for word, d in MACROS.items():
            if d != m and re.search(r"\b" + word + r"\b", text):
                need.add(d)
        if not uses[m] and lib4:
            chosen = lib4
        else:
            needL = {n for n in need if n.startswith(OWN)} | set(kept)
            chosen = sorted(n for n in needL
                            if not any(n in clo_of(o) for o in needL if o != n))
        clo = set()
        for d in chosen:
            clo |= {d} | clo_of(d)
        for d in other:
            clo |= {d} | old.get(d, set())
        lost = sorted(n for n in need
                      if not n.startswith(OWN + ("Init.",)) and n not in clo)
        lost = [n for n in lost if not any(n in old.get(o, set()) for o in lost if o != n)]
        new_imports[m] = (chosen, lost)
        new_clo[m] = clo | set(lost)
        for n in lost:
            new_clo[m] |= old.get(n, set())
        if set(chosen) != set(lib4) or lost:
            changed.append(m)

    for m in changed:
        chosen, lost = new_imports[m]
        print(f"{m}: own imports {len([l for l in open(source(m)) if l.startswith(OWN_IMPORT)])}"
              f" -> {len(chosen)}" + (f", adds {' '.join(lost)}" if lost else ""))
        if args.write:
            lines = open(source(m)).read().split("\n")
            idx = [i for i, l in enumerate(lines) if l.startswith("import ")]
            keep_other = [lines[i] for i in idx
                          if not lines[i].startswith(OWN_IMPORT)]
            block = keep_other + [f"import {n}" for n in lost] + \
                [next((lines[i] for i in idx if lines[i].split()[1] == n), f"import {n}")
                 for n in chosen]
            rest = [l for i, l in enumerate(lines) if i not in idx]
            at = idx[0]
            rest[at:at] = block
            open(source(m), "w").write("\n".join(rest))
    print(f"{len(changed)} of {len(mods)} files {'rewritten' if args.write else 'would change'}")

if __name__ == "__main__":
    main()
