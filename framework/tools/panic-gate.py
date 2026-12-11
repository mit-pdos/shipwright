#!/usr/bin/env python3

import argparse
import os
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
ENTRIES = os.path.join(TOOLS, "panic-entries.txt")

def toolchain():
    lean = subprocess.run(["elan", "which", "lean"], capture_output=True,
                          text=True, check=True).stdout.strip()
    return os.path.basename(os.path.dirname(os.path.dirname(
        os.path.realpath(lean))))

def entries_current():
    try:
        with open(ENTRIES) as f:
            head = f.readline().strip()
    except OSError:
        return False
    return head == f"# toolchain: {toolchain()}"

def run(cmd):
    print("+ " + " ".join(cmd), flush=True)
    return subprocess.run(cmd).returncode

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--name", required=True)
    ap.add_argument("--theorems", required=True)
    ap.add_argument("--exec", required=True)
    ap.add_argument("--cut")
    ap.add_argument("--exe")
    ap.add_argument("--outdir", required=True)
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--keep-going", action="store_true")
    ap.add_argument("--expect-fail", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.outdir, exist_ok=True)
    keep = a.keep_going or a.expect_fail
    failed = []

    if not entries_current():
        if run([sys.executable, os.path.join(TOOLS, "panic-entries.py")]):
            print("panic gate: tools/panic-entries.py failed", file=sys.stderr)
            return 1

    report = os.path.join(a.outdir, f"panics-{a.name}.txt")
    syms = os.path.join(a.outdir, f"panic-symbols-{a.name}.txt")
    cmd = [a.lake, "env", "lean", "--run", os.path.join(TOOLS, "LeanTcb.lean"),
           "--theorems", a.theorems, "--exec", a.exec,
           "--panic-entries", ENTRIES, "--panics", report,
           "--panic-symbols", syms, "--panics-only", "--panic-gate"]
    if a.cut:
        cmd += ["--cut", a.cut]
    rc = run(cmd)
    if rc not in (0, 1):
        print(f"panic gate: LeanTcb.lean failed ({rc})", file=sys.stderr)
        return 1
    if rc:
        failed.append("IR gate")
        if not keep:
            return 1

    if a.exe:
        if run([a.lake, "build", a.exe]):
            print(f"panic gate: lake build {a.exe} failed", file=sys.stderr)
            return 1
        rc = run([sys.executable, os.path.join(TOOLS, "panic-xcheck.py"),
                  "--binary", os.path.join(".lake", "build", "bin", a.exe),
                  "--symbols", syms, "--out",
                  os.path.join(a.outdir, f"panic-xcheck-{a.name}.txt"),
                  "--gate"])
        if rc not in (0, 1):
            print(f"panic gate: panic-xcheck.py failed ({rc})", file=sys.stderr)
            return 1
        if rc:
            failed.append("binary cross-check")

    checks = 2 if a.exe else 1
    if a.expect_fail:
        if len(failed) == checks:
            print(f"panic gate negative test {a.name}: rejected by "
                  f"{' and '.join(failed)}, as it must be")
            return 0
        print(f"panic gate negative test {a.name}: FAILED, the planted code "
              f"passed a check (rejected only by {failed or 'none'})",
              file=sys.stderr)
        return 1
    if failed:
        print(f"panic gate {a.name}: FAILED ({', '.join(failed)})",
              file=sys.stderr)
        return 1
    print(f"panic gate {a.name}: passed ({checks} checks)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
