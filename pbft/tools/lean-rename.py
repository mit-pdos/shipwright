#!/usr/bin/python3

'Rename Lean declarations everywhere they are used, from the built .ilean files.'

import argparse
import glob
import json
import os
import re
import sys
from collections import defaultdict

decls_at = defaultdict(set)

IDENT_COMP = r"(?:«[^»]*»|[^\s.«»()\[\]{},:@⟨⟩]+)"

def split_name(text):
    return re.findall(IDENT_COMP, text)

def unquote(comp):
    return comp[1:-1] if comp.startswith("«") else comp

def private_split(name):
    m = re.match(r"^(_private\.(?:[^.]+\.)*?0\.)(.*)$", name)
    return (m.group(1), m.group(2)) if m else ("", name)

class Renamer:
    def __init__(self, mapping):
        self.mapping = mapping

    def new_name(self, old):
        prefix, rest = private_split(old)
        comps = rest.split(".")
        for k in range(len(comps), 0, -1):
            head = ".".join(comps[:k])
            if head in self.mapping:
                return prefix + ".".join([self.mapping[head]] + comps[k:])
        return None

def load_mapping(path):
    mapping = {}
    with open(path) as f:
        for line in f:
            line = line.split("#", 1)[0].rstrip("\n")
            if not line.strip():
                continue
            old, new = line.split("\t")
            mapping[old.strip()] = new.strip()
    return mapping

def source_of(module, roots, src_dir="."):
    rel = module.replace(".", os.sep) + ".lean"
    if rel.split(os.sep)[0] not in roots:
        return None
    path = rel if src_dir == "." else os.path.join(src_dir, rel)
    return path if os.path.isfile(path) else None

def collect_ranges(srcs, roots):
    ranges = defaultdict(set)
    spans = defaultdict(list)
    for src_dir in srcs:
        build = os.path.join(src_dir, ".lake", "build", "lib", "lean")
        for root in roots:
            for ilean in glob.glob(os.path.join(build, root, "**", "*.ilean"), recursive=True):
                with open(ilean) as f:
                    data = json.load(f)
                src = source_of(data["module"], roots, src_dir)
                if src is None:
                    continue
                for name, rng in data.get("decls", {}).items():
                    spans[src].append((rng[0], rng[2]))
                    l0, c0, l1, c1 = rng[4:8]
                    decls_at[src].add((l0, c0, c1))
                    if l0 == l1:
                        ranges[src].add((l0, c0, c1, name))
                for key, ref in data["references"].items():
                    ident = json.loads(key)
                    if "c" not in ident:
                        continue
                    name = ident["c"]["n"]
                    spots = list(ref.get("usages", []))
                    if ref.get("definition") and ident["c"]["m"] == data["module"]:
                        spots.append(ref["definition"] + [name])
                        d = ref["definition"]
                        if d[0] == d[2]:
                            decls_at[src].add((d[0], d[1], d[3]))
                    for spot in spots:
                        l0, c0, l1, c1 = spot[:4]
                        if l0 == l1:
                            ranges[src].add((l0, c0, c1, name))
    return ranges, spans

def rewrite(text, old, new):
    m = re.match(r"^([@.]?)(.*)$", text, re.S)
    lead, body = m.group(1), m.group(2)
    comps = split_name(body)
    if not comps or ".".join(comps) != body:
        return None
    oc = private_split(old)[1].split(".")
    nc = private_split(new)[1].split(".")
    k = 0
    while k < len(comps) and k < len(oc) and unquote(comps[-1 - k]) == oc[-1 - k]:
        k += 1
    if k == 0 or len(nc) < k:
        return None
    if oc[:-1] != nc[:-1]:
        if lead == "." or len(comps) > k:
            return None
        return lead + ".".join(quote(c) for c in nc)
    tail = nc[-k:]
    out = comps[:len(comps) - k] + [quote(c) for c in tail]
    return lead + ".".join(out)

KEYWORDS = set("""
at by do else end export fun have if import in instance let local match
mutual namespace open private protected section show then theorem universe
variable where with deriving from omit unseal abbrev axiom def example
inductive structure class macro syntax notation infix infixl infixr prefix
postfix attribute noncomputable partial unsafe opaque calc nomatch nofun
termination_by decreasing_by suffices obtain return for unless try catch
finally mut break continue extends fun λ Type Sort Prop forall exists
""".split())

def quote(comp):
    return "«%s»" % comp if comp in KEYWORDS else comp

def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--map", required=True)
    parser.add_argument("--src", nargs="+", default=[".", "../framework"])
    parser.add_argument("--roots", nargs="+",
                        default=["Lib4", "Server", "Framework", "FrameworkTest"])
    parser.add_argument("--root-names",
                        help="file of root-level names a bare new name must not shadow")
    parser.add_argument("--exclude", nargs="*", default=[],
                        help="source files (glob patterns) to leave alone")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--report")
    args = parser.parse_args()

    renamer = Renamer(load_mapping(args.map))
    root_names = set()
    if args.root_names:
        with open(args.root_names) as f:
            root_names = set(f.read().split())
    ranges, spans = collect_ranges(args.src, args.roots)
    report = []
    total = 0
    excluded = set()
    for pat in args.exclude:
        excluded.update(glob.glob(pat, recursive=True))
    for src in sorted(ranges):
        if src in excluded:
            continue
        with open(src) as f:
            lines = f.read().split("\n")
        edits = {}
        edit_const = {}
        decl_sites = decls_at[src]
        for (l, c0, c1, name) in ranges[src]:
            new = renamer.new_name(name)
            if new is None or new == name:
                continue
            text = lines[l][c0:c1]
            repl = rewrite(text, name, new)
            if repl is None:
                if private_split(name)[1].split(".")[-1] in text:
                    report.append("%s:%d:%d: kept %r (%s)" % (src, l + 1, c0, text, name))
                continue
            if repl == text:
                continue
            key = (l, c0, c1)
            if key in edits and edits[key] != repl:
                report.append("%s:%d:%d: conflict %r -> %r / %r"
                              % (src, l + 1, c0, text, edits[key], repl))
                continue
            edits[key] = repl
            edit_const[key] = name
        edited = set(edits)
        for (l, c0, c1), repl in list(edits.items()):
            bare = repl.lstrip("@")
            if "." in bare or bare.startswith("«") or (l, c0, c1) in decl_sites:
                continue
            if re.match(r"\s*:=", lines[l][c1:]):
                continue
            if re.match(r"^\s*\|\s*$", lines[l][:c0]):
                continue
            if c0 > 0 and lines[l][c0 - 1] == ".":
                continue
            enclosing = [sp for sp in spans[src] if sp[0] <= l <= sp[1]]
            if not enclosing:
                continue
            a, b = min(enclosing, key=lambda sp: sp[1] - sp[0])
            word = re.compile(r"(?<![\w.'!?])" + re.escape(bare) + r"(?![\w'!?])")
            clash = bare in root_names
            for ln in range(a, b + 1):
                if clash:
                    break
                for m in word.finditer(lines[ln]):
                    if not any(k[0] == ln and k[1] <= m.start() < k[2] for k in edited):
                        clash = True
                        break
                if clash:
                    break
            if clash:
                name = edit_const[(l, c0, c1)]
                full_new = private_split(renamer.new_name(name))[1]
                edits[(l, c0, c1)] = ("@" if repl.startswith("@") else "") + ".".join(
                    quote(c) for c in full_new.split("."))
                report.append("%s:%d:%d: qualified %s (captured)" % (src, l + 1, c0, full_new))
        bylines = defaultdict(list)
        for (l, c0, c1), repl in edits.items():
            bylines[l].append((c0, c1, repl))
        for l, es in bylines.items():
            es.sort(key=lambda e: (e[0], -e[1]))
            kept, end = [], -1
            for c0, c1, repl in es:
                if c0 < end:
                    report.append("%s:%d:%d: overlapping edit skipped" % (src, l + 1, c0))
                    continue
                kept.append((c0, c1, repl))
                end = c1
            line = lines[l]
            for c0, c1, repl in reversed(kept):
                line = line[:c0] + repl + line[c1:]
            lines[l] = line
            total += len(kept)
        if bylines and not args.dry_run:
            with open(src, "w") as f:
                f.write("\n".join(lines))
    print("lean-rename: %d edits%s" % (total, " (dry run)" if args.dry_run else ""))
    if args.report:
        with open(args.report, "w") as f:
            f.write("\n".join(report) + "\n")
    print("lean-rename: %d ranges reported" % len(report))

if __name__ == "__main__":
    main()
