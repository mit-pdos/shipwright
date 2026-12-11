#!/usr/bin/python3

"Give every declaration of the library its name under Lean's conventions."

import argparse
import re
import sys
from collections import defaultdict

KEYWORDS = set("""
at by do else end export fun have if import in instance let local match
mutual namespace open private protected section show then theorem universe
variable where with deriving from omit unseal abbrev axiom def example
inductive structure class macro syntax notation infix infixl infixr prefix
postfix attribute noncomputable partial unsafe opaque calc nomatch nofun
termination_by decreasing_by suffices obtain return for unless try catch
finally mut break continue extends fun Type Sort Prop forall exists this
rec sorry admit nonrec
""".split())

RESERVED = {"and", "or", "not", "xor", "sub", "add", "mul", "div", "mod", "id",
            "default", "nat", "set", "map", "function", "at", "end", "rec",
            "instance", "unseal"}

AUX = re.compile(r"^(eq_\d+|eq_def|match_\d+|proof_\d+|splitter|mk|injEq|inj|sizeOf_spec|"
                 r"induct|mutual_induct|ext_iff|elim|fun_cases|congr_simp|"
                 r"partial_correctness|noConfusionType|noConfusion|casesOn|recOn|brecOn|binductionOn|below|ibelow|ctorIdx|toCtorIdx|ctorElim|ctorElimType|_.*|\d+)$")

WORD = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|\d+|[!?']+")

def words(s):
    return WORD.findall(s)

def lower_camel(s):
    m = re.match(r"^([A-Z]+)(.*)$", s)
    if not m:
        return s
    run, rest = m.group(1), m.group(2)
    if rest and rest[0].islower() and len(run) > 1:
        return run[:-1].lower() + run[-1] + rest
    return run.lower() + rest

def upper_camel(s):
    return s[:1].upper() + s[1:]

class Namer:
    def __init__(self, decls):
        self.decls = decls
        self.known = set()
        self.spelling = {}
        for name, kind, ret, flags in decls:
            last = name.split(".")[-1]
            if kind == "theorem" or not last[:1].isupper():
                continue
            self.known.add(last)
            self.spelling.setdefault(last.lower(), last)

    def snake_segment(self, seg):
        if not seg or not seg[0].isupper():
            return seg
        if seg in self.known:
            return lower_camel(seg)
        ws = words(seg)
        if "".join(ws) != seg:
            return seg.lower()
        out, i = [], 0
        while i < len(ws):
            for j in range(len(ws), i, -1):
                cand = "".join(ws[i:j])
                if j - i > 1 and cand in self.known:
                    piece = lower_camel(cand)
                    break
            else:
                j = i + 1
                piece = ws[i].lower() if not ws[i][0] in "!?'" else ws[i]
            if piece[0].isdigit() or piece[0] in "!?'":
                if out:
                    out[-1] += piece
                else:
                    out.append(piece)
            else:
                out.append(piece)
            i = j
        return "_".join(out)

    def snake(self, s):
        tail = re.search(r"'*$", s).group(0)
        body = s[:len(s) - len(tail)] if tail else s
        segs = body.split("_")
        out = "_".join(self.snake_segment(g) for g in segs)
        out = re.sub(r"__+", "_", out)
        return out + tail

    def data_name(self, s):
        if s.endswith("_") and s[:-1] and lower_camel(s[:-1]) not in RESERVED:
            s = s[:-1]
        return lower_camel(s)

    def new_last(self, last, kind, ret, flags):
        if kind in ("inductive", "structure", "class"):
            return upper_camel(last)
        if kind == "ctor":
            return self.data_name(last)
        if "projection" in flags:
            if ret == "prop":
                return self.snake(last)
            if ret == "type":
                return self.spelling.get(last.lower(), upper_camel(last))
            return lower_camel(last)
        if kind == "theorem" or ret == "prop":
            return self.snake(last)
        if ret == "type":
            return upper_camel(last)
        return self.data_name(last)

def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("decls")
    parser.add_argument("out")
    parser.add_argument("--roots")
    parser.add_argument("--report")
    args = parser.parse_args()
    roots = set()
    if args.roots:
        with open(args.roots) as f:
            roots = set(f.read().split())

    decls = []
    with open(args.decls) as f:
        for line in f:
            name, module, kind, ret, flags = line.rstrip("\n").split("\t")
            decls.append((name, kind, ret, set(flags.split(",")) - {""}))
    namer = Namer(decls)
    existing = {d[0] for d in decls}

    own = {}
    for name, kind, ret, flags in decls:
        last = name.split(".")[-1]
        if (flags & {"aux", "generated", "instance"} or kind in ("rec", "quot")
                or AUX.match(last) or (kind == "ctor" and last == "mk")):
            continue
        new = namer.new_last(last, kind, ret, flags)
        if new in KEYWORDS or (new in roots and new != last):
            new += "_"
        if new != last:
            own[name] = new

    def full(name):
        comps = name.split(".")
        out = []
        for k in range(1, len(comps) + 1):
            prefix = ".".join(comps[:k])
            out.append(own.get(prefix, comps[k - 1]))
        return ".".join(out)

    renames = {}
    for name, kind, ret, flags in decls:
        if any(".".join(name.split(".")[:k]) in own for k in range(1, name.count(".") + 2)):
            new = full(name)
            if new != name:
                renames[name] = new
    report = []
    targets = defaultdict(list)
    for old, new in renames.items():
        targets[new].append(old)
    kept = existing - set(renames)
    for new, olds in sorted(targets.items()):
        if len(olds) > 1 or new in kept:
            for old in olds:
                report.append("collision: %s -> %s (with %s)"
                              % (old, new, ", ".join(sorted(set(olds) - {old}) or [new])))
                renames.pop(old, None)
    with open(args.out, "w") as f:
        f.write("# Lean name before\tLean name after (tools/lean-names.py)\n")
        for old in sorted(renames):
            comps = old.split(".")
            parent = ".".join(comps[:-1])
            if old in own or parent not in renames:
                f.write("%s\t%s\n" % (old, renames[old]))
    print("lean-names: %d declarations renamed, %d collisions" % (len(renames), len(report)))
    if args.report:
        with open(args.report, "w") as f:
            f.write("\n".join(report) + "\n")

if __name__ == "__main__":
    main()
