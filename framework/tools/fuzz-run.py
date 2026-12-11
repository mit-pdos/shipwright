#!/usr/bin/env python3

import argparse
import os
import resource
import signal
import subprocess
import sys
import time

def tail(path, n=15):
    try:
        with open(path, "rb") as f:
            f.seek(0, os.SEEK_END)
            f.seek(max(0, f.tell() - 8192))
            lines = f.read().decode("utf-8", "replace").splitlines()
        return lines[-n:]
    except OSError:
        return []

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--time", type=int, required=True)
    ap.add_argument("--grace", type=int, default=600)
    ap.add_argument("--keep-going", action="store_true")
    ap.add_argument("--info", action="append", default=[])
    ap.add_argument("jobs", nargs="+")
    a = ap.parse_args()

    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    want = 65535 if hard == resource.RLIM_INFINITY else min(hard, 65535)
    if soft != resource.RLIM_INFINITY and soft < want:
        resource.setrlimit(resource.RLIMIT_NOFILE, (want, hard))

    os.makedirs(a.out, exist_ok=True)
    jobs = []
    for j in a.jobs:
        name, units, cmd = j.split("|", 2)
        jobs.append((name, float(units), cmd))

    failed, noted = [], []
    for name, units, cmd in jobs:
        limit = int(units * a.time) + a.grace
        out = os.path.join(a.out, name + ".out")
        err = os.path.join(a.out, name + ".err")
        print(f"fuzz {name:<22}", end="", flush=True)
        t0 = time.monotonic()
        with open(out, "wb") as fo, open(err, "wb") as fe:
            p = subprocess.Popen(["bash", "-c", cmd], stdout=fo, stderr=fe,
                                 stdin=subprocess.DEVNULL,
                                 start_new_session=True)
            try:
                rc = p.wait(timeout=limit)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                rc = 124
        dt = time.monotonic() - t0
        if rc == 0:
            print(f" PASS  {dt:6.0f}s")
            continue
        why = "timed out" if rc == 124 else f"exit {rc}"
        info = name in a.info
        print(f" {'NOTE' if info else 'FAIL'}  {dt:6.0f}s  ({why}"
              f"{', known open findings: does not fail make fuzz' if info else ''})")
        print(f"     command: {cmd}")
        print(f"     output:  {out}, {err}")
        for line in tail(err):
            print(f"     | {line}")
        if info:
            noted.append(name)
            continue
        failed.append(name)
        if not a.keep_going:
            break

    ran = "" if a.keep_going or not failed else " (stopped at the first failure; KEEP_GOING=1 runs the rest)"
    if failed:
        print(f"fuzz: FAILED: {' '.join(failed)}{ran}")
        return 1
    print(f"fuzz: {len(jobs) - len(noted)} of {len(jobs)} jobs passed"
          + (f" ({len(noted)} informational with findings: {' '.join(noted)})" if noted else "")
          + f"; output in {a.out}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
