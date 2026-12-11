#!/usr/bin/env python3
"Tests of the TCB's line counter, LeanTcb.lean's codeLines."

import argparse
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
TOOL = HERE / "LeanTcb.lean"

CASES = [
    ("plain", "def a := 1\n\ndef b := 2\n", [1, 3]),
    ("line comment", "-- c\ndef a := 1 -- c\n  -- c\n", [2]),
    ("block comment", "/- a\n b -/\ndef a := 1\n", [3]),
    ("nested block comment", "/- a /- b\n -/ c\n -/\ndef a := 1\n", [4]),
    ("doc comments", "/-! m\n-/\n/-- d -/\ndef a := 1\n/-- d\n  e -/\ndef b := 1\n",
     [4, 7]),
    ("code after comment", "/- a -/ def a := 1\n/- b\n-/ def b := 1\n", [1, 3]),
    ("comment between code", "def a :=\n  -- c\n  /- d -/\n  1\n", [1, 4]),
    ("string gap", 'def a := "x\\\n  y"\n-- c\ndef b := 1\n', [1, 2, 4]),
    ("string gaps then comments",
     'def a := s!"x\\\n  y\\\n  z"\n\n/-- d -/\ndef b := 1\n-- c\n', [1, 2, 3, 6]),
    ("gap line opening with --", 'def a := "x\\\n  -- y"\ndef b := 1\n', [1, 2, 3]),
    ("multi-line string", 'def a := "x\n-- y\n/- z"\ndef b := 1\n', [1, 2, 3, 4]),
    ("escaped backslash before newline", 'def a := "x\\\\"\n-- c\ndef b := 1\n',
     [1, 3]),
    ("escaped quote", 'def a := "x\\" -- y"\n-- c\ndef b := 1\n', [1, 3]),
    ("comment markers in a string", 'def a := "-- /- x"\n-- c\ndef b := 1\n',
     [1, 3]),
    ("char literal quote", "def a := '\"'\n-- c\ndef b := \"--\"\n", [1, 3]),
    ("char literal escapes", "def a := ['\\'', '\\\\', '\\n']\n-- c\ndef b := 1\n",
     [1, 3]),
    ("char literal dash", "def a := '-'\n-- c\ndef b := 1\n", [1, 3]),
    ("prime in a name", "def a' := 1\n-- c\ndef b' := a'\n", [1, 3]),
    ("no trailing newline", "def a := 1\n-- c", [1]),
]

def run_tool(lean, tool, files, cwd):
    out = subprocess.run([lean, "--run", tool, "--code-lines", *files],
                         cwd=cwd, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit("tcb-lines-test: LeanTcb --code-lines failed:\n" + out.stderr)
    res = {}
    for line in out.stdout.splitlines():
        f, n, *code = line.split(" ")
        res[f] = (int(n), {int(c) for c in code})
    return res

def lean_files(lean4):
    for dirpath, dirnames, filenames in os.walk(lean4):
        dirnames[:] = sorted(d for d in dirnames
                             if d != ".lake" and not d.startswith("."))
        for f in sorted(filenames):
            if f.endswith(".lean"):
                yield os.path.join(dirpath, f)

def check_invariants(path, text, n, code, fails):
    lines = text.split("\n")
    if n != len(lines):
        fails.append("%s: %d lines counted, the file has %d" % (path, n, len(lines)))
        return False
    for k, s in enumerate(lines, 1):
        t = s.strip()
        if k in code and t == "":
            fails.append("%s:%d: a blank line counted as code" % (path, k))
            return False
        cont = k > 1 and lines[k - 2].endswith("\\")
        if k in code and t.startswith(("--", "/-")) and not cont:
            fails.append("%s:%d: a line opening with a comment counted as code: %s"
                         % (path, k, t[:60]))
            return False
    return True

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--lean4", default=str(HERE.parent.parent),
                   help="the packages' top directory (default: lean4/)")
    p.add_argument("--lean", default="lean")
    p.add_argument("--tool", default=str(TOOL),
                   help="the LeanTcb.lean to test (default: this directory's)")
    a = p.parse_args()
    fails = []
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        names = {}
        for i, (name, src, _) in enumerate(CASES):
            f = tmp / ("case%02d.lean" % i)
            f.write_text(src)
            names[str(f)] = i
        files = list(lean_files(a.lean4))
        texts = {}
        stripped = {}
        for i, f in enumerate(files):
            texts[f] = pathlib.Path(f).read_text()
        res = run_tool(a.lean, a.tool, list(names) + files, HERE.parent)
        for f, i in names.items():
            name, src, want = CASES[i]
            n, code = res[f]
            if code != set(want) or n != len(src.split("\n")):
                fails.append("case %r: code lines %s (of %d), expected %s (of %d)"
                             % (name, sorted(code), n, want, len(src.split("\n"))))
        good = []
        for f in files:
            n, code = res[f]
            if check_invariants(f, texts[f], n, code, fails):
                good.append(f)
        for i, f in enumerate(good):
            n, code = res[f]
            lines = texts[f].split("\n")
            kept = [s for k, s in enumerate(lines, 1)
                    if k in code or s.strip() == ""]
            g = tmp / ("stripped%05d.lean" % i)
            g.write_text("\n".join(kept))
            stripped[str(g)] = (f, len(code))
        res2 = run_tool(a.lean, a.tool, list(stripped), HERE.parent)
        for g, (f, before) in stripped.items():
            after = len(res2[g][1])
            if after != before:
                fails.append("%s: %d lines of code, %d once its comment-only "
                             "lines are deleted" % (f, before, after))
    print("tcb-lines-test: %d cases, %d files (%d stripped)"
          % (len(CASES), len(files), len(stripped)))
    for x in fails:
        print("FAIL " + x)
    if fails:
        print("tcb-lines-test: %d failures" % len(fails))
        return 1
    print("tcb-lines-test: ok")
    return 0

if __name__ == "__main__":
    sys.exit(main())
