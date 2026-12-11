#!/usr/bin/env python3

import argparse, collections, gzip, os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import perfcalib as pc

KERNEL = 0xffff000000000000

CATS = [
    ("kernel", r"^\[kernel\]$"),
    ("md5", r"(?i)md5"),
    ("sha1 (link MACs)", r"(?i)^sha1_|hmac|SHA1"),
    ("sha2", r"(?i)sha256|sha512"),
    ("rsa verify (OpenSSL)", r"^(bn_|BN_|RSA_|rsa_|ossl_rsa|ossl_bn|bin2bn|bn2bin|EVP_|OPENSSL_|ossl_)"),
    ("ed25519", r"(?i)ed25519|ge25519|curve25519|fe25519|lb_verify|lb_sign"),
    ("RsaRing poll (ours)", r"RsaRing"),
    ("memcpy/memmove", r"memcpy|memmove|memset"),
    ("lean alloc/free/rc", r"lean_alloc|lean_free|lean_dec_ref|lean_inc_ref|lean_del|^mi_|_mi_|lean_mark_mt|lean_mark_persistent"),
]

def cpu_threads(side):
    try:
        t0 = float((side / "t0").read_text()); t1 = float((side / "t1").read_text())
    except OSError:
        return [], 0
    a = {l.split()[0]: l.split() for l in (side / "threads0").read_text().splitlines() if l.strip()}
    b = {l.split()[0]: l.split() for l in (side / "threads1").read_text().splitlines() if l.strip()}
    hz = os.sysconf("SC_CLK_TCK")
    res = []
    for tid, f in b.items():
        if tid in a:
            d = (int(f[2]) + int(f[3]) - int(a[tid][2]) - int(a[tid][3])) / hz
            res.append((tid, f[1], d))
    return res, t1 - t0

def host_stat(side, dt):
    out = {}
    try:
        s0 = [int(x) for x in (side / "stat0").read_text().split()[1:]]
        s1 = [int(x) for x in (side / "stat1").read_text().split()[1:]]
        tot = sum(s1) - sum(s0); idle = (s1[3] + s1[4]) - (s0[3] + s0[4])
        out["cpu_pct"] = 100.0 * (tot - idle) / tot if tot else 0
        def nd(p):
            r = t = 0
            for l in p.read_text().splitlines()[2:]:
                n, v = l.split(":", 1); v = v.split()
                if n.strip() == "lo": continue
                r += int(v[0]); t += int(v[8])
            return r, t
        r0, x0 = nd(side / "netdev0"); r1, x1 = nd(side / "netdev1")
        out["rx_MBs"] = (r1 - r0) / dt / 1e6; out["tx_MBs"] = (x1 - x0) / dt / 1e6
    except (OSError, IndexError, ValueError):
        pass
    return out

def jstack_names(side):
    names, frames = {}, collections.defaultdict(collections.Counter)
    files = sorted(side.glob("js.*"))
    for f in files:
        txt = f.read_text(errors="replace")
        for blk in txt.split("\n\n"):
            m = re.match(r'"([^"]+)".*nid=0x([0-9a-f]+)', blk.strip())
            if not m: continue
            name, tid = m.group(1), str(int(m.group(2), 16))
            names[tid] = name
            if "java.lang.Thread.State: RUNNABLE" in blk:
                at = re.findall(r"^\s+at (\S+)", blk, re.M)
                if at:
                    frames[group(name)][" <- ".join(at[:3])] += 1
    return names, frames, len(files)

def group(name):
    return re.sub(r"\d+", "#", name)

def perf_lines(data, symfs=None, fields="comm,tid,ip,sym,dso"):
    with tempfile.TemporaryDirectory(prefix="profan-") as tmp:
        raw = pathlib.Path(tmp) / "perf.data"
        with gzip.open(data, "rb") as s, open(raw, "wb") as d:
            while True:
                b = s.read(1 << 20)
                if not b: break
                d.write(b)
        argv = ["perf", "script", "-i", str(raw), "-F", fields, "--no-inline"]
        if symfs: argv += ["--symfs", str(symfs)]
        r = subprocess.run(argv, capture_output=True, text=True, errors="replace")
        return r.stdout.splitlines()

def samples(lines):
    out, chain, tid = [], [], None
    for line in lines:
        if line.startswith("\t") or line.startswith("    "):
            p = line.strip().split(None, 1)
            if not p: continue
            try: ip = int(p[0], 16)
            except ValueError: continue
            rest = p[1] if len(p) > 1 else "[unknown]"
            m = re.match(r"(.*?)(?:\+0x[0-9a-f]+)? \((.*)\)$", rest)
            sym, dso = (m.group(1), m.group(2)) if m else (rest, "?")
            chain.append((ip, sym.strip(), dso))
        elif not line.strip():
            if chain: out.append((tid, chain))
            chain = []
        else:
            if chain: out.append((tid, chain))
            chain = []
            parts = line.split()
            tid = parts[-1] if parts else None
            if tid and not tid.isdigit():
                tid = next((x for x in reversed(parts) if x.isdigit()), None)
    if chain: out.append((tid, chain))
    return out

def java_perf(side):
    data = side / "perf.data.gz"
    if not data.exists(): return None
    where = collections.Counter(); ksym = collections.Counter()
    for tid, ch in samples(perf_lines(data)):
        ip, sym, dso = ch[0]
        if ip >= KERNEL or "kernel" in dso:
            where["kernel"] += 1; ksym[sym] += 1
        elif "libjvm" in dso: where["libjvm (GC, interpreter, runtime)"] += 1
        elif "perf-" in dso or dso in ("[unknown]", "?", "unknown"): where["JIT code (unsymbolized)"] += 1
        elif "libc" in dso: where["libc"] += 1
        else: where[os.path.basename(dso)] += 1
    return where, ksym

def ours_perf(run, h, server):
    data = run / ("perf-host%d.data.gz" % h)
    if not data.exists(): return None
    exe = (run / ("perf-host%d.exe" % h))
    remote = exe.read_text().strip() if exe.exists() else ""
    with tempfile.TemporaryDirectory(prefix="profan-sym-") as tmp:
        symfs = None
        if remote:
            symfs = pathlib.Path(tmp)
            dst = symfs / remote.lstrip("/"); dst.parent.mkdir(parents=True)
            os.symlink(os.path.abspath(server), dst)
        sm = samples(perf_lines(data, symfs, "comm,tid,ip,sym,dso"))
    per = collections.defaultdict(lambda: {"n": 0, "leaf": collections.Counter(),
                                           "incl": collections.Counter(), "cat": collections.Counter()})
    for tid, ch in sm:
        t = per[tid]; t["n"] += 1
        syms = ["[kernel]" if ip >= KERNEL else s for ip, s, _ in ch]
        t["leaf"][syms[0]] += 1
        for s in set(syms): t["incl"][s] += 1
        cat = "other (Lean code)"
        for s in syms:
            hit = next((c for c, pat in CATS if re.search(pat, s)), None)
            if hit:
                cat = hit; break
        t["cat"][cat] += 1
    return per

def fmt_counter(c, total, k=8, w=90):
    return ["      %5.1f%%  %s" % (100.0 * n / total, s[:w]) for s, n in c.most_common(k)] if total else []

def main():
    p = argparse.ArgumentParser()
    p.add_argument("dir")
    p.add_argument("--server", required=True, help="the comparison's unstripped calibrated server")
    p.add_argument("--sweep-server", help="the sweep's (payments) unstripped calibrated server")
    p.add_argument("--top-threads", type=int, default=10)
    a = p.parse_args()
    root = pathlib.Path(a.dir)
    for setting in ["bs-0-0", "bs-1024-1024", "ours-0-0", "ours-1024-1024", "ours-pay"]:
        sd = root / setting
        if not sd.exists(): continue
        print("=" * 100); print(setting); print("=" * 100)
        java = setting.startswith("bs")
        runs = [d for d in sd.rglob("*-c*-t1") if d.is_dir()]
        run = runs[0] if runs else None
        for h in range(4):
            side = sd / "side" / ("host%d" % h)
            th, dt = cpu_threads(side)
            if not dt: print("host %d: no side data" % h); continue
            hs = host_stat(side, dt)
            names, frames, nj = jstack_names(side) if java else ({}, {}, 0)
            tot = sum(c for _, _, c in th)
            print("\nhost %d: window %.1f s, host CPU %.0f%% (of 4 vCPUs), rx %.1f MB/s, tx %.1f MB/s, process CPU %.2f cores"
                  % (h, dt, hs.get("cpu_pct", -1), hs.get("rx_MBs", -1), hs.get("tx_MBs", -1), tot / dt))
            print("  busiest threads (%% of a core):")
            for tid, nm, c in sorted(th, key=lambda x: -x[2])[:a.top_threads]:
                print("    %6s %5.1f%%  %s" % (tid, 100 * c / dt, names.get(tid, nm)))
            if java:
                g = collections.Counter()
                for tid, nm, c in th: g[group(names.get(tid, nm))] += c
                print("  by thread group (cores): " + ", ".join("%s %.2f" % (k, v / dt) for k, v in g.most_common(8)))
                print("  jstack (%d samples): RUNNABLE top frames per group" % nj)
                for grp in sorted(frames, key=lambda k: -sum(frames[k].values()))[:5]:
                    f = frames[grp]; n = sum(f.values())
                    print("    %s (%d)" % (grp, n))
                    for s, k in f.most_common(4):
                        print("      %4d  %s" % (k, s[:150]))
                jp = java_perf(side)
                if jp:
                    where, ksym = jp; n = sum(where.values())
                    print("  perf (%d samples), leaf by place: " % n + ", ".join("%s %.1f%%" % (k, 100.0 * v / n) for k, v in where.most_common()))
                    print("  perf top kernel symbols:"); print("\n".join(fmt_counter(ksym, n, 6)))
            elif run is not None:
                server = a.sweep_server if setting == "ours-pay" and a.sweep_server else a.server
                per = ours_perf(run, h, server)
                if per:
                    n = sum(t["n"] for t in per.values())
                    allcat = collections.Counter()
                    for t in per.values(): allcat.update(t["cat"])
                    print("  perf (%d samples), by category: " % n + ", ".join("%s %.1f%%" % (k, 100.0 * v / n) for k, v in allcat.most_common()))
                    for tid, t in sorted(per.items(), key=lambda kv: -kv[1]["n"])[:5]:
                        nm = next((x for i, x, _ in th if i == tid), "?")
                        print("    thread %s (%s): %.1f%% of samples; categories: %s" % (
                            tid, nm, 100.0 * t["n"] / n,
                            ", ".join("%s %.0f%%" % (k, 100.0 * v / t["n"]) for k, v in t["cat"].most_common(6))))
                        print("     leaf:"); print("\n".join(fmt_counter(t["leaf"], t["n"], 8)))
                        inc = collections.Counter({k: v for k, v in t["incl"].items()
                                                   if k.startswith("lp_") and v < 0.45 * t["n"]})
                        print("     inclusive (Lean functions under 45%):"); print("\n".join(fmt_counter(inc, t["n"], 12)))
        print()

if __name__ == "__main__":
    main()
