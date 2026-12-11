#!/usr/bin/env python3

import argparse, hashlib, io, json, math, os, pathlib, re, shlex, struct, subprocess, sys, tarfile, time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
sys.path.insert(0, str(HERE))
import netbench as nb
import perfcalib as pc
import evalmeasure as em

WORK = HERE / "bftsmart" / "work"
BFT = pathlib.Path(os.environ.get("BFTSMART_DIR") or WORK / "bft-smart")
JDK = pathlib.Path(os.environ.get("BFTSMART_JDK") or WORK / "zulu1.7.0_51-7.3.0.4-x86lx64")
RHOME = "bs2014"
LIBS = ["slf4j-api-1.5.8.jar", "slf4j-jdk14-1.5.8.jar", "netty-3.1.1.GA.jar", "commons-codec-1.5.jar"]
CP = ":".join(["$HOME/%s/bft/bin/BFT-SMaRt.jar" % RHOME] + ["$HOME/%s/bft/lib/%s" % (RHOME, l) for l in LIBS]
              + ["$HOME/%s/bft/harness" % RHOME])
JAVA = "$HOME/%s/jdk/bin/java" % RHOME
R = 4
BASEPORT = 11000
STAMP = "import sys,time\nfor l in sys.stdin:\n    sys.stdout.write('%.3f %s' % (time.time(), l)); sys.stdout.flush()\n"

def tar_of(entries):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as t:
        for arc, path in entries:
            t.add(str(path), arcname=arc)
    return buf.getvalue()

def setup(args, hosts, stage):
    for need in (BFT / "bin/BFT-SMaRt.jar", JDK / "bin/javac"):
        if not need.exists():
            sys.exit("bsbench: no %s: run bench/bftsmart/setup.sh (or set BFTSMART_DIR "
                     "and BFTSMART_JDK)" % need)
    cls = stage / "harness"
    cls.mkdir(parents=True, exist_ok=True)
    cpl = ":".join([str(BFT / "bin/BFT-SMaRt.jar")] + [str(BFT / "lib" / l) for l in LIBS])
    subprocess.run([str(JDK / "bin/javac"), "-source", "1.7", "-target", "1.7", "-cp", cpl, "-d", str(cls)]
                   + [str(p) for p in (HERE / "bftsmart/harness").glob("*.java")], check=True)
    cfg = stage / "config"
    if not cfg.exists():
        subprocess.run(["cp", "-r", str(BFT / "config"), str(cfg)], check=True)
    subprocess.run([str(JDK / "bin/java"), "-cp", cpl + ":" + str(cls), "KeyGen", "1001", "2600"],
                   cwd=str(stage), check=True)
    data = tar_of([("bft/bin/BFT-SMaRt.jar", BFT / "bin/BFT-SMaRt.jar")]
                  + [("bft/lib/" + l, BFT / "lib" / l) for l in LIBS]
                  + [("bft/harness", cls), ("bft/config", cfg), ("mon.py", HERE / "mon.py")])
    (stage / "stamp.py").write_text(STAMP)

    jdk_tgz = None

    def one(h):
        nonlocal jdk_tgz
        if hosts.run(h, "test -x ~/%s/jdk/bin/java && echo yes || true" % RHOME).strip() != "yes":
            if jdk_tgz is None:
                jdk_tgz = tar_of([(JDK.name, JDK)])
            hosts.run(h, "set -e; mkdir -p ~/%s; cd ~/%s; tar xzf -; ln -sfn %s jdk"
                      % (RHOME, RHOME, JDK.name), stdin=jdk_tgz, timeout=900)
        hosts.run(h, "sudo -n systemctl set-property --runtime user-$(id -u).slice TasksMax=infinity "
                     ">/dev/null 2>&1 || true", check=False)
        perf = hosts.run(h, pc.PERF_PREP, check=False).strip() if h < R else "-"
        hosts.run(h, "set -e; mkdir -p ~/%s; cd ~/%s; rm -rf bft; tar xzf -; cat > stamp.py <<'X'\n%sX\n"
                  "pkill -f '[T]hroughputLatencyServer|[B]enchClient' || true" % (RHOME, RHOME, STAMP),
                  stdin=data)
        return hosts.run(h, "cd ~/%s && sha256sum bft/bin/BFT-SMaRt.jar | cut -c1-16; ls bft/config/keys | wc -l; "
                         "jdk/bin/javap -p -cp bft/bin/BFT-SMaRt.jar -c bftsmart.tom.ServiceProxy | "
                         "grep -A16 'getReplyQuorum()' | grep -c getCurrentViewF || true" % RHOME).split() + [perf]
    res = hosts.each(list(range(len(hosts.book))), one)
    for h, r in enumerate(res):
        print("host %d: jar %s, %s key files, f+1 patch %s%s" % (h, r[0], r[1], "yes" if r[2] != "0" else "NO",
                                                                 "" if r[3] == "-" else "; " + r[3]))

def system_config(req_sigs=1):
    txt = (BFT / "config/system.config").read_text()
    txt, k = re.subn(r"(?m)^system.communication.useSignatures = .*$",
                     "system.communication.useSignatures = %d" % req_sigs, txt)
    assert k == 1
    return txt

def hosts_config(hosts):
    lines = ["%d %s %d" % (i, hosts.entry(i)["private_ip"], BASEPORT + 10 * i) for i in range(R)]
    lines.append("7001 127.0.0.1 11100")
    return "\n".join(lines) + "\n"

def placement(C, client_hosts):
    H = len(client_hosts)
    share = [C // H + (1 if j < C % H else 0) for j in range(H)]
    jvms, nid = [], 1001
    for j, h in enumerate(client_hosts):
        if not share[j]:
            continue
        k = math.ceil(share[j] / 100.0)
        for q in range(k):
            t = share[j] // k + (1 if q < share[j] % k else 0)
            jvms.append((h, nid, t))
            nid += t
    return jvms

def run_one(args, hosts, C, req, rep, trial):
    name = "bs-%d-%d-c%d-t%d" % (req, rep, C, trial)
    out = pathlib.Path(args.outdir) / name
    if out.exists():
        subprocess.run(["rm", "-rf", str(out)])
    out.mkdir(parents=True)
    allh = list(range(len(hosts.book)))
    client_hosts = list(range(R, len(hosts.book)))
    rdir = "~/%s/runs/%s" % (RHOME, name)
    sysc, hostc = system_config(1), hosts_config(hosts)
    jvms = placement(C, client_hosts)
    used = sorted(set(range(R)) | {h for h, _, _ in jvms})
    print("%s: %d clients in %d JVMs on %d hosts" % (name, C, len(jvms), len(used) - R), flush=True)

    def prep(h):
        hosts.run(h, "pkill -f '[T]hroughputLatencyServer|[B]enchClient'; pkill -f '^python3 (.*/)?mon[.]py'; rm -rf ~/%s/runs; mkdir -p %s && "
                  "cp -r ~/%s/bft/config %s/ && rm -f %s/config/currentView && cat > %s/config/system.config"
                  % (RHOME, rdir, RHOME, rdir, rdir, rdir), stdin=sysc.encode(), check=False)
        hosts.run(h, "cat > %s/config/hosts.config" % rdir, stdin=hostc.encode())
        hosts.run(h, "cd %s && setsid -f python3 ~/%s/mon.py mon.csv 900 MONSTOP%s > /dev/null 2>&1 < /dev/null"
                  % (rdir, RHOME, " threads" if h < R else ""))
    hosts.each(allh, prep)
    t_start = time.time()
    for i in range(R):
        hosts.run(i, "cd %s && ulimit -n 65535; setsid -f bash -c %s > /dev/null 2>&1 < /dev/null" % (
            rdir, shlex.quote("%s %s -cp %s bftsmart.demo.microbenchmarks.ThroughputLatencyServer %d 1000 %d 0 false "
                              "2>&1 | python3 -u ~/%s/stamp.py > server%d.log" % (
                                  JAVA, args.server_jvm, CP, i, rep, RHOME, i))))
    deadline = time.time() + 120
    while True:
        peers = hosts.each(list(range(R)), lambda i: hosts.run(
            i, "grep -o 'Diffie-Hellman complete with [0-9]*' %s/server%d.log 2>/dev/null | sort -u | wc -l"
               % (rdir, i), check=False).strip())
        if all(p.isdigit() and int(p) >= R - 1 for p in peers):
            break
        if time.time() > deadline:
            print("  replicas not connected after 120 s: %s" % peers)
            break
        time.sleep(1)
    t_dh = time.time()
    print("  replicas connected after %.1f s" % (t_dh - t_start), flush=True)
    time.sleep(args.settle)
    by_host = {}
    for k, (h, first, th) in enumerate(jvms):
        by_host.setdefault(h, []).append((k, first, th))

    def start_clients(h):
        body = " ".join("%s %s -cp %s BenchClient %d %d %d c%d.ops %d STOP > c%d.log 2>&1 &" % (
            JAVA, args.client_jvm, CP, first, th, req, k, args.max_seconds, k) for k, first, th in by_host[h]) + " wait"
        hosts.run(h, "cd %s && ulimit -n 65535; setsid -f bash -c %s > /dev/null 2>&1 < /dev/null"
                  % (rdir, shlex.quote(body)))
    t_cl = time.time()
    hosts.each(sorted(by_host), start_clients)
    tc = None
    while time.time() < t_cl + args.connect_wait:
        res = hosts.each(sorted(by_host), lambda h: hosts.run(
            h, "cd %s && cat c*.log 2>/dev/null | awk '/^FIRST/{n++; if ($3>m) m=$3} END{print n+0, m+0}'" % rdir,
            check=False).split())
        n = sum(int(r[0]) for r in res)
        if n >= C:
            tc = max(int(r[1]) for r in res) / 1e6
            break
        time.sleep(2)
    if tc is None:
        print("  only %d of %d clients completed within %d s; stopping" % (n, C, args.connect_wait), flush=True)
        stop_at = time.time() + 5
    else:
        print("  tc %.1f s after the clients started; stopping at tc + %d" % (tc - t_cl, args.until), flush=True)
        stop_at = tc + args.until
    while time.time() < stop_at:
        time.sleep(min(10, max(0.1, stop_at - time.time())))
        if time.time() < stop_at - 1:
            r = hosts.run(R, "cd %s && tail -qn 1 c0.log" % rdir, check=False).strip()
            print("  %4.0f s after tc: host %d JVM 0: %s" % (time.time() - (tc or t_cl), R, r), flush=True)
    t_stop = time.time()
    hosts.each(sorted(by_host), lambda h: hosts.run(h, "touch %s/STOP" % rdir))
    deadline = time.time() + 60
    while time.time() < deadline:
        d = hosts.each(sorted(by_host), lambda h: hosts.run(
            h, "cd %s && grep -l '^DONE' c*.log 2>/dev/null | wc -l" % rdir, check=False).strip())
        if sum(int(x or 0) for x in d) >= len(jvms):
            break
        time.sleep(1)

    def stop_all(h):
        hosts.run(h, "touch %s/MONSTOP; sleep 1.5; pkill -f '[T]hroughputLatencyServer|[B]enchClient'; true" % rdir,
                  check=False)
    hosts.each(allh, stop_all)

    def fetch(h):
        data = hosts.run(h, "cd %s && tar czf - mon.csv server*.log c*.log c*.ops 2>/dev/null" % rdir,
                         check=False, binary=True, timeout=600)
        d = out / ("host%d" % h)
        d.mkdir()
        subprocess.run(["tar", "xzf", "-", "-C", str(d)], input=data, stderr=subprocess.DEVNULL)
    hosts.each(allh, fetch)
    hosts.each(allh, lambda h: hosts.run(h, "rm -rf %s" % rdir, check=False))
    run = {"system": "bftsmart", "name": name, "clients": C, "client_hosts": len(client_hosts), "req": req, "rep": rep, "trial": trial,
           "jvms": jvms, "t_start": t_start, "t_dh": t_dh, "t_clients": t_cl, "t_stop": t_stop,
           "server_jvm": args.server_jvm, "client_jvm": args.client_jvm}
    (out / "run.json").write_text(json.dumps(run, indent=1) + "\n")
    res = analyse(out, run, client_hosts)
    subprocess.run("gzip -f host*/c*.ops", shell=True, cwd=str(out))
    with open(pathlib.Path(args.outdir) / "results.jsonl", "a") as f:
        f.write(json.dumps({k: v for k, v in res.items() if k != "per_second_from_tc"}) + "\n")
    return res

def read_ops(path):
    if str(path).endswith(".gz"):
        import gzip
        b = gzip.decompress(path.read_bytes())
    else:
        b = path.read_bytes()
    rec = struct.Struct(">iqqi")
    for off in range(0, len(b) - len(b) % rec.size, rec.size):
        yield rec.unpack_from(b, off)

def analyse(out, run, client_hosts):
    ops, nulls, badlen = {}, 0, 0
    for p in sorted(out.glob("host*/c*.ops")) + sorted(out.glob("host*/c*.ops.gz")):
        for cid, s, e, ln in read_ops(p):
            ops.setdefault(cid, []).append((e, (e - s) / 1000.0))
            if ln < 0:
                nulls += 1
            elif ln != run["rep"]:
                badlen += 1
    r = em.measure(ops, run["clients"], run_end_us=run["t_stop"] * 1e6)
    r.update({k: run[k] for k in ("system", "name", "clients", "req", "rep", "trial")})
    r["null_replies"], r["bad_reply_len"] = nulls, badlen
    reasons = list(r.get("valid_reasons", []))
    if nulls:
        reasons.append("%d null replies" % nulls)
    if badlen:
        reasons.append("%d replies of the wrong length" % badlen)
    lo, hi = r.get("window", [0, 0])
    lc = {}
    for i in range(R):
        txt = (out / ("host%d" % i) / ("server%d.log" % i)).read_text(errors="replace")
        ticks = sum(1 for l in txt.splitlines() if "LC_MSG received: type LOCAL, regency -1" in l)
        n_lc = sum(1 for l in txt.splitlines()
                   if re.search(r"Timeout for messages|LC_MSG received: type (STOP|STOPDATA|SYNC)|regency [1-9]", l))
        exc = 0
        for l in txt.splitlines():
            ts = l.split(" ", 1)[0]
            try:
                t = float(ts)
            except ValueError:
                continue
            if t * 1e6 < hi and re.search(r"Exception|Error|SEVERE", l):
                exc += 1
        lc[i] = {"leader_change_lines": n_lc, "timer_ticks": ticks, "exceptions_to_window_end": exc}
        if n_lc:
            reasons.append("replica %d: %d leader-change lines" % (i, n_lc))
        if exc:
            reasons.append("replica %d: %d exception lines before the window's end" % (i, exc))
        if i == 0 and lo:
            k = sum(1 for l in txt.splitlines() if "Throughput =" in l and lo <= float(l.split(" ", 1)[0]) * 1e6 < hi)
            r["leader_throughput"] = round(k * 1000 / em.WIN, 1)
    r["replicas"] = lc
    if r.get("leader_throughput") and r.get("throughput"):
        d = r["throughput"] / r["leader_throughput"] - 1
        r["client_vs_leader"] = round(d * 100, 2)
        if abs(d) > 0.05:
            reasons.append("client vs leader throughput differ by %.1f%%" % (d * 100))
    jvm_bad = []
    for p in sorted(out.glob("host*/c*.log")):
        t = p.read_text(errors="replace")
        m = re.search(r"DONE ops=(\d+) nulls=(\d+) stuck=(\d+)", t)
        if not m or m.group(3) != "0":
            jvm_bad.append("%s: %s" % (p.relative_to(out), m.group(0) if m else "no DONE"))
    if jvm_bad:
        reasons.append("client JVMs: " + "; ".join(jvm_bad[:5]))
    mon = {}
    for h in range(len(client_hosts) + R):
        p = out / ("host%d" % h) / "mon.csv"
        if p.exists():
            import csv
            mon[h] = list(csv.DictReader(p.open()))
    if lo:
        r["monitor"] = em.monitor_summary(mon, lo / 1e6, hi / 1e6, client_hosts, list(range(R)))
        if any(v["swap_mb_max"] > 0 or v["memavail_mb_min"] < 2000 for v in r["monitor"]["hosts"].values()):
            reasons.append("memory alert")
    r["steady_start_s"] = em.steady_start(r.get("per_second_from_tc", []))
    r["valid"] = not reasons
    r["valid_reasons"] = reasons
    (out / "result.json").write_text(json.dumps(r, indent=1) + "\n")
    print_result(r)
    return r

def print_result(r):
    m = r.get("monitor", {})
    print("%s: %s ops/s (first 10 s %s, last 10 s %s), mean %s ms, p50 %s, p99 %s; leader %s; "
          "client CPU mean %s%% max %s%%; replicas' busiest thread %s%%, host CPU max %s%%%s; steady from tc+%s s; %s" % (
              r["name"], r.get("throughput"), r.get("rate_first10"), r.get("rate_last10"), r.get("lat_mean_ms"),
              r.get("lat_p50_ms"), r.get("lat_p99_ms"), r.get("leader_throughput"), m.get("client_cpu_mean"),
              m.get("client_cpu_max"), m.get("replica_thread_max"), m.get("replica_cpu_max"), em.cb_note(m),
              r.get("steady_start_s"),
              "VALID" if r.get("valid") else "INVALID: " + "; ".join(r.get("valid_reasons", []))), flush=True)

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--addrbook", default=os.environ.get("EVAL_ADDRBOOK") or str(HERE.parent.parent / "addrbook.json"),
                   help="replicas first (default $EVAL_ADDRBOOK, the Makefile's merged book, else addrbook.json at the top level)")
    p.add_argument("--ssh-key", default=os.environ.get("NB_SSH_KEY") or os.path.expanduser("~/.ssh/consensus-key.pem"))
    p.add_argument("--ssh-user", default=os.environ.get("NB_SSH_USER") or "ec2-user")
    p.add_argument("--outdir", default=str(HERE / "results"))
    p.add_argument("--stage", default=str(HERE / "bftsmart/stage"))
    p.add_argument("--setup", action="store_true")
    p.add_argument("--clients", nargs="+", type=int, default=[])
    p.add_argument("--req", type=int, default=0)
    p.add_argument("--rep", type=int, default=0)
    p.add_argument("--trial", type=int, default=1)
    p.add_argument("--settle", type=float, default=2.0)
    p.add_argument("--connect-wait", type=int, default=180)
    p.add_argument("--until", type=float, default=110.0)
    p.add_argument("--max-seconds", type=int, default=600)
    p.add_argument("--server-jvm", default="")
    p.add_argument("--client-jvm", default="")
    p.add_argument("--reanalyse", nargs="*")
    args = p.parse_args()
    if args.reanalyse:
        for d in args.reanalyse:
            d = pathlib.Path(d)
            run = json.loads((d / "run.json").read_text())
            analyse(d, run, list(range(R, R + int(run.get("client_hosts", 12)))))
        return
    book = json.loads(pathlib.Path(args.addrbook).read_text())
    hosts = nb.Hosts(args, book)
    try:
        if args.setup:
            setup(args, hosts, pathlib.Path(args.stage))
        for C in args.clients:
            run_one(args, hosts, C, args.req, args.rep, args.trial)
    finally:
        hosts.close()

if __name__ == "__main__":
    main()
