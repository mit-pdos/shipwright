#!/usr/bin/env python3

'Run the benchmark on a cluster of remote hosts, for a long time.'

import argparse
import concurrent.futures
import csv
import datetime
import hashlib
import json
import math
import os
import pathlib
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import localbench
from localbench import elapsed, emit, fifths, percentile, read_samples
import leanprof
import netplot

WORKLOADS = ("pay", "kv")
MODES = ("serial", "parallel")
PORT_STRIDE = 100
PORT_SPAN = 5000
PAY_NSAMPLES = 100 * 1000 * 1000
REMOTE = "netbench"

RESULT_FIELDS = [
    "run", "trial", "profiled", "workload", "mode", "pool", "nodes", "kv_rate",
    "seconds", "capacity", "allotment", "period", "log_window", "wall_s",
    "offered", "committed", "commit_frac",
    "throughput_cps", "win_throughput_cps",
    "lat_mean_ms", "lat_p50_ms", "lat_p90_ms", "lat_p99_ms",
    "lat_min_ms", "lat_max_ms",
    "rate_first_cps", "rate_last_cps", "lat_first_ms", "lat_last_ms",
    "cpu_total_s", "cpu_per_commit_ms", "maxrss_mean_kb", "maxrss_max_kb",
    "killed", "failed",
    "epoch_changes", "max_epoch", "conn_lost", "conn_opened", "conn_recovered",
    "pin",
]

NODE_FIELDS = [
    "run", "trial", "profiled", "workload", "mode", "pool", "nodes", "node",
    "host",
    "offered", "committed", "span_s", "throughput_cps",
    "lat_mean_ms", "lat_p50_ms", "lat_p99_ms", "lat_max_ms",
    "cpu_s", "maxrss_kb", "status", "pin",
]

EVENT_FIELDS = [
    "run", "trial", "profiled", "workload", "mode", "pool", "nodes", "node",
    "t_s", "wall", "phase", "kind", "peer", "detail",
]

TIMELINE_FIELDS = [
    "run", "trial", "profiled", "workload", "mode", "pool", "nodes", "t_s",
    "commits", "throughput_cps", "lat_mean_ms", "lat_p50_ms", "lat_p99_ms",
]

class Hosts:

    def __init__(self, args, book):
        self.args = args
        self.book = book
        self.order = list(range(len(book)))
        self.ctl = tempfile.mkdtemp(prefix="nb-ssh-")

    def use(self, indices):
        self.order = list(indices)

    def entry(self, i):
        return self.book[self.order[i]]

    def addr(self, i):
        entry = self.entry(i)
        return entry.get("public_ip") or entry["private_ip"]

    def name(self, i):
        return self.entry(i).get("instance_id") or self.addr(i)

    def ssh_argv(self, i, command):
        a = self.args
        return ["ssh", "-i", a.ssh_key, "-o", "BatchMode=yes",
                "-o", "StrictHostKeyChecking=accept-new",
                "-o", "ConnectTimeout=15", "-o", "ServerAliveInterval=15",
                "-o", "ServerAliveCountMax=8",
                "-o", "ControlMaster=auto",
                "-o", "ControlPath=%s/%%C" % self.ctl,
                "-o", "ControlPersist=900",
                "%s@%s" % (a.ssh_user, self.addr(i)), command]

    def run(self, i, command, stdin=None, check=True, timeout=600,
            binary=False):
        proc = subprocess.run(self.ssh_argv(i, command), input=stdin,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              timeout=timeout)
        if check and proc.returncode:
            raise RuntimeError("host %d (%s): %s: exit %d: %s"
                               % (i, self.addr(i), command[:60],
                                  proc.returncode,
                                  proc.stderr.decode(errors="replace").strip()))
        return proc.stdout if binary else proc.stdout.decode(errors="replace")

    def each(self, hosts, fn):
        with concurrent.futures.ThreadPoolExecutor(len(hosts) or 1) as ex:
            return list(ex.map(fn, hosts))

    def close(self):
        for entry in self.book:
            addr = entry.get("public_ip") or entry["private_ip"]
            subprocess.run(["ssh", "-o", "ControlPath=%s/%%C" % self.ctl,
                            "-O", "exit", "%s@%s" % (self.args.ssh_user, addr)],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        shutil.rmtree(self.ctl, ignore_errors=True)

PROBE = r"""
echo "cores=$(nproc)"
echo "cpu=$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//')"
echo "mem_mb=$(awk '/MemTotal/ {print int($2/1024)}' /proc/meminfo)"
echo "arch=$(uname -m)"
echo "kernel=$(uname -r)"
echo "os=$(. /etc/os-release 2>/dev/null && echo "$PRETTY_NAME")"
echo "glibc=$(ldd --version 2>/dev/null | head -1 | awk '{print $NF}')"
echo "hostname=$(hostname)"
T=$(curl -s -m 2 -X PUT -H 'X-aws-ec2-metadata-token-ttl-seconds: 60' \
    http://169.254.169.254/latest/api/token 2>/dev/null)
md() { curl -s -m 2 ${T:+-H "X-aws-ec2-metadata-token: $T"} \
    http://169.254.169.254/latest/meta-data/$1 2>/dev/null; }
echo "instance_type=$(md instance-type)"
echo "zone=$(md placement/availability-zone)"
echo "time=$(test -x /usr/bin/time && /usr/bin/time -f ok true 2>&1 >/dev/null)"
"""

def probe(hosts, i):
    info = {"host": i, "book_index": hosts.order[i],
            "instance_id": hosts.entry(i).get("instance_id", ""),
            "private_ip": hosts.entry(i)["private_ip"],
            "ssh_addr": hosts.addr(i)}
    for line in hosts.run(i, PROBE).splitlines():
        key, sep, value = line.partition("=")
        if sep:
            info[key] = value.strip()
    info["has_time"] = info.pop("time", "") == "ok"
    info["cores"] = int(info.get("cores") or 0)
    return info

PIN = r"""
cd %(rdir)s || exit 1
exec > node%(node)d.pin 2>&1
end=$(( $(date +%%s) + %(limit)d ))
sys=/sys/devices/system/cpu
command -v taskset >/dev/null || { echo "unpinned: no taskset"; exit 0; }
A=%(cpu)d
if [ $A -lt 0 ]; then
  last=$(ls -d $sys/cpu[0-9]* | sed 's/.*cpu//' | sort -n | tail -1)
  A=$(cut -d, -f1 $sys/cpu$last/topology/thread_siblings_list | cut -d- -f1)
fi
[ -r $sys/cpu$A/topology/thread_siblings ] || { echo "unpinned: no CPU $A"; exit 0; }
sib=$(( 16#$(tr -d ',\n' < $sys/cpu$A/topology/thread_siblings) ))
P=
while [ -z "$P" ] && [ $(date +%%s) -lt $end ]; do
  sleep 0.2
  [ -f node%(node)d.pid ] || continue
  for p in $(pgrep -g "$(cat node%(node)d.pid)"); do
    grep -qx protocol /proc/$p/task/*/comm 2>/dev/null && P=$p
  done
done
[ -n "$P" ] || { echo "unpinned: no protocol thread"; exit 0; }
all=$(( 16#$(taskset -p $P | sed 's/.*: //') ))
rest=$(( all & ~sib ))
one=$(( 1 << A ))
[ $rest -ne 0 ] || { echo "unpinned: no CPU outside $A's core"; exit 0; }
list=; c=0
while [ $(( rest >> c )) -ne 0 ]; do
  [ $(( rest >> c & 1 )) -eq 1 ] && list=$list${list:+,}$c
  c=$(( c + 1 ))
done
t0=$(date +%%s)
changes=0
while [ -d /proc/$P ] && [ $(date +%%s) -lt $end ]; do
  threads=0
  for d in /proc/$P/task/*; do
    t=${d##*/}
    name=$(cat $d/comm 2>/dev/null) || continue
    want=$rest; [ "$name" = protocol ] && want=$one
    have=$(taskset -p $t 2>/dev/null | sed 's/.*: //')
    [ -n "$have" ] || continue
    threads=$(( threads + 1 ))
    [ $(( 16#$have )) -eq $want ] && continue
    taskset -p $(printf %%x $want) $t >/dev/null 2>&1 || continue
    changes=$(( changes + 1 ))
    echo "$(( $(date +%%s) - t0 )) $t $name $(taskset -cp $t | sed 's/.*: //')"
  done
  [ -z "$state" ] && state=1 && echo "first pass: $threads threads"
  sleep 1
done
echo "pinned protocol $A rest $list threads $threads changes $changes"
"""

def start_pinning(args, hosts, which, rdir):
    if args.pin != "protocol":
        return {}
    return {i: subprocess.Popen(
        hosts.ssh_argv(i, PIN % {"rdir": rdir, "node": i, "cpu": args.pin_cpu,
                                 "limit": args.seconds + args.grace + 30}),
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL) for i in which}

def stop_pinning(pinners):
    for proc in pinners.values():
        try:
            proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()

def parse_pin(path):
    try:
        lines = path.read_text().splitlines()
    except OSError:
        return ""
    for line in reversed(lines):
        if line.startswith(("pinned ", "unpinned")):
            return line
    return "unpinned: unfinished" if lines else ""

SCREEN = r"""
for r in $(seq %d); do
  s=$(date +%%s%%N)
  awk 'BEGIN { x = 0; for (i = 0; i < %d; i++) x += i %% 7; print x > "/dev/null" }'
  e=$(date +%%s%%N)
  echo $(( (e - s) / 1000000 ))
done
"""
SCREEN_LOOP = 30 * 1000 * 1000

def screen(args, hosts):
    script = SCREEN % (args.screen_reps, SCREEN_LOOP)

    def one(i):
        rec = {"book_index": hosts.order[i],
               "instance_id": hosts.entry(i).get("instance_id", ""),
               "private_ip": hosts.entry(i)["private_ip"],
               "ssh_addr": hosts.addr(i), "times_ms": [], "best_ms": None,
               "over_median": None, "healthy": False, "reason": ""}
        try:
            out = hosts.run(i, script, timeout=60 + 30 * args.screen_reps)
            rec["times_ms"] = [int(x) for x in out.split()]
        except (RuntimeError, subprocess.TimeoutExpired, ValueError) as e:
            rec["reason"] = "no answer: %s" % (
                str(e).strip().splitlines() or ["?"])[-1]
            return rec
        if len(rec["times_ms"]) != args.screen_reps:
            rec["reason"] = "no answer: %d timings" % len(rec["times_ms"])
            return rec
        rec["best_ms"] = min(rec["times_ms"])
        return rec

    recs = hosts.each(list(range(len(hosts.order))), one)
    bests = [r["best_ms"] for r in recs if r["best_ms"] is not None]
    median = statistics.median(bests) if bests else None
    for r in recs:
        if r["best_ms"] is None:
            continue
        r["over_median"] = round(r["best_ms"] / median - 1, 4)
        if r["over_median"] > args.screen_tolerance:
            r["reason"] = "slow: %+.1f%% over the median %d ms" % (
                100 * r["over_median"], median)
        else:
            r["healthy"] = True
    return {"loop": SCREEN_LOOP, "reps": args.screen_reps,
            "tolerance": args.screen_tolerance, "median_ms": median,
            "hosts": recs}

def sizes_for(args, healthy):
    if args.requested_nodes:
        return [n for n in args.requested_nodes if n <= healthy]
    return list(range(4, healthy + 1, 3))

def bundle(args, staging):
    binary = os.path.abspath(args.server)
    digest = hashlib.sha256(pathlib.Path(binary).read_bytes()).hexdigest()[:16]
    shutil.rmtree(staging, ignore_errors=True)
    (staging / "lib").mkdir(parents=True)
    if shutil.which("strip"):
        subprocess.run(["strip", "-o", str(staging / "server"), binary],
                       check=True)
    else:
        shutil.copy2(binary, staging / "server")
    loader = None
    libs = []
    for line in subprocess.run(["ldd", binary], stdout=subprocess.PIPE,
                               check=True, text=True).stdout.splitlines():
        line = line.strip()
        m = re.match(r"(\S+) => (\S+) \(", line) or re.match(r"(/\S+) \(", line)
        if not m:
            continue
        path = m.group(m.lastindex)
        name = os.path.basename(m.group(1))
        shutil.copy2(os.path.realpath(path), staging / "lib" / name)
        libs.append(name)
        if "ld-linux" in name:
            loader = name
    if not loader:
        sys.exit("netbench: ldd names no dynamic loader for %s" % binary)
    tgz = staging.parent / "bundle.tgz"
    subprocess.run(["tar", "czf", str(tgz), "-C", str(staging), "server", "lib"],
                   check=True)
    return digest, loader, libs, tgz

def deploy(hosts, which, digest, loader, tgz):
    home = "%s/b-%s" % (REMOTE, digest)

    def one(i):
        have = hosts.run(i, "test -x %s/server && echo yes || true" % home).strip()
        if have != "yes":
            hosts.run(i, "set -e; mkdir -p %s; rm -rf %s.tmp; mkdir %s.tmp; "
                         "tar xzf - -C %s.tmp; mv %s.tmp %s"
                      % (REMOTE, home, home, home, home, home),
                      stdin=tgz.read_bytes())
        hosts.run(i, "cd %s && for d in b-*; do [ \"$d\" = b-%s ] || rm -rf \"$d\"; "
                     "done" % (REMOTE, digest))
        out = hosts.run(i, "%s/lib/%s --library-path %s/lib %s/server -h 2>&1 "
                           "| head -1" % (home, loader, home, home))
        if "Usage" not in out:
            raise RuntimeError("host %d: the server does not start: %s"
                               % (i, out.strip()))
        return "copied" if have != "yes" else "present"
    return hosts.each(which, one)

def cleanup(hosts, which):
    hosts.each(which, lambda i: hosts.run(
        i, "for p in %s/runs/*/node*.pid; do [ -f \"$p\" ] && "
           "kill -9 -- -$(cat \"$p\") 2>/dev/null; done; rm -rf %s/runs; true"
           % (REMOTE, REMOTE), check=False))

def software(args, digest, libs, loader):
    pkg = pathlib.Path(HERE).parent

    def out(argv, cwd=pkg):
        try:
            return subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL, text=True,
                                  timeout=60).stdout.strip()
        except (OSError, subprocess.SubprocessError):
            return ""
    deps = {}
    try:
        manifest = json.loads((pkg / "lake-manifest.json").read_text())
        for p in manifest.get("packages", []):
            deps[p["name"]] = (p.get("rev") or p.get("dir") or "")[:12] + (
                " (%s)" % p["inputRev"] if p.get("inputRev") else "")
    except (OSError, ValueError):
        pass
    libc = out(["/lib64/libc.so.6"]).splitlines()
    return {
        "server_digest": digest,
        "server": os.path.abspath(args.server),
        "lean_toolchain": (pkg / "lean-toolchain").read_text().strip()
        if (pkg / "lean-toolchain").exists() else "",
        "lean": out(["lean", "--version"]),
        "lake": out(["lake", "--version"]),
        "git_commit": out(["git", "rev-parse", "HEAD"]),
        "git_branch": out(["git", "rev-parse", "--abbrev-ref", "HEAD"]),
        "git_dirty": bool(out(["git", "status", "--porcelain",
                               "--untracked-files=no"])),
        "lake_dependencies": deps,
        "bundled_libraries": libs,
        "bundled_loader": loader,
        "bundled_glibc": libc[0] if libc else "",
        "openssl": out(["openssl", "version"]),
        "libcrypto": "dynamic (bundled)" if any("libcrypto" in l for l in libs)
        else "linked statically",
        "build_host": "%s, %s, %d cores" % (platform.platform(),
                                            platform.machine(),
                                            os.cpu_count() or 0),
        "python": platform.python_version(),
    }

def run_name(workload, nodes, pool, trial, profiled=False):
    return "%s-n%d%s-%s" % (workload, nodes, "-par" if pool else "",
                            "prof" if profiled else "t%d" % trial)

def checkpoints(args, nodes):
    period = args.period or args.period_per_node * nodes
    window = args.log_window or args.window_per_node * nodes
    return period, window

def parse_time(path):
    try:
        words = path.read_text().split()
        return float(words[1]) + float(words[2]), int(words[3])
    except (OSError, ValueError, IndexError):
        return None

def parse_offered(path, node):
    try:
        m = re.search(r"^node-%d: (\d+)/(\d+)$" % node, path.read_text(),
                      re.MULTILINE)
    except OSError:
        return None
    return int(m.group(2)) if m else None

RECEIVED = re.compile(r"^item received (\d+) @ (\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d"
                      r"(?:\.\d+)?)", re.MULTILINE)

def wall_us(stamp):
    head, _, frac = stamp.partition(".")
    t = datetime.datetime.strptime(head, "%Y-%m-%dT%H:%M:%S").replace(
        tzinfo=datetime.timezone.utc).timestamp()
    return int(t * 1e6) + int((frac + "000000")[:6])

def commits_from_out(path):
    try:
        text = path.read_text(errors="replace")
    except OSError:
        return []
    return sorted(wall_us(m.group(2)) for m in RECEIVED.finditer(text))

EVENT = re.compile(r"^event (\S+) @ (\S+) \+0000 UTC: node(\d+) ?(.*)$",
                   re.MULTILINE)

def parse_events(path):
    try:
        text = path.read_text(errors="replace")
    except OSError:
        return []
    out = []
    for m in EVENT.finditer(text):
        rest = m.group(4)
        head, sep, reason = rest.partition("reason=")
        details = dict(w.split("=", 1) for w in head.split() if "=" in w)
        if sep:
            details["reason"] = reason
        out.append((m.group(1), wall_us(m.group(2)), details))
    return out

def peer_node(peer, book, outbound):
    if outbound:
        return book.index(peer) if peer in book else None
    host = peer.rpartition(":")[0]
    hits = [i for i, b in enumerate(book) if b.rpartition(":")[0] == host]
    return hits[0] if len(hits) == 1 else None

def run_events(ident, outdir, which):
    try:
        book = json.loads((outdir / "addrbook.json").read_text())
    except (OSError, ValueError):
        book = []
    per_node = {i: parse_events(outdir / ("node%d.out" % i)) for i in which}
    stops = [w for evs in per_node.values() for k, w, _ in evs
             if k == "stopping"]
    stop = min(stops) if stops else None
    setups = [w for evs in per_node.values() for k, w, _ in evs
              if k == "setup-done"]
    start = max(setups) if len(setups) == len(which) else None
    rows = []
    for i, evs in per_node.items():
        setup = next((w for k, w, _ in evs if k == "setup-done"), None)
        for kind, w, d in evs:
            first_epoch = kind == "epoch" and d.get("from") == "-"
            if (start is None or w <= start or kind == "setup-done"
                    or first_epoch):
                phase = "setup"
            elif stop is not None and w >= stop:
                phase = "shutdown"
            else:
                phase = "run"
            peer = None
            if kind in ("inbound-open", "inbound-closed"):
                peer = peer_node(d.get("peer", ""), book, False)
            elif kind == "outbound-open":
                peer = peer_node(d.get("peer", ""), book, True)
            elif kind == "outbound-lost":
                peer = int(d["dest"]) if d.get("dest", "").isdigit() else None
            rows.append(dict(ident, **{
                "node": i,
                "t_s": "%.3f" % ((w - setup) / 1e6) if setup is not None else "",
                "wall": datetime.datetime.fromtimestamp(
                    w / 1e6, datetime.timezone.utc).strftime(
                        "%Y-%m-%dT%H:%M:%S.%fZ"),
                "phase": phase, "kind": kind,
                "peer": "" if peer is None else peer,
                "detail": " ".join("%s=%s" % kv for kv in d.items()),
            }))
    rows.sort(key=lambda r: r["wall"])
    during = [r for r in rows if r["phase"] == "run"]
    changes = [r for r in during if r["kind"] == "epoch"]
    epochs = [int(r["detail"].rpartition("to=")[2]) for r in rows
              if r["kind"] == "epoch" and r["detail"].rpartition("to=")[2].isdigit()]
    lost = [r for r in during if r["kind"] in ("inbound-closed", "outbound-lost")]
    opened = [r for r in during if r["kind"] in ("inbound-open", "outbound-open")]
    recovered = 0
    for l in lost:
        pair = {l["node"], l["peer"]}
        if any(o["wall"] > l["wall"] and {o["node"], o["peer"]} == pair
               for o in opened):
            recovered += 1
    counts = {"epoch_changes": len(changes),
              "max_epoch": max(epochs) if epochs else "",
              "conn_lost": len(lost), "conn_opened": len(opened),
              "conn_recovered": recovered}
    return rows, counts

def status_of(rc):
    if rc == 0:
        return "exit 0"
    if rc in (124, 137):
        return "killed"
    if rc == 255:
        return "ssh failed"
    return "exit %d" % rc

def run_one(args, hosts, info, point, index):
    trial, workload, nodes, pool, profiled = point
    name = run_name(workload, nodes, pool, trial, profiled)
    outdir = pathlib.Path(args.outdir) / name
    outdir.mkdir(parents=True, exist_ok=True)
    which = list(range(nodes))
    port = args.port + (index * PORT_STRIDE) % PORT_SPAN
    period, log_window = checkpoints(args, nodes)
    capacity = args.capacity or args.allotment * nodes + 1
    home = "%s/b-%s" % (REMOTE, args.digest)
    rdir = "%s/runs/%s" % (REMOTE, name)
    book = ["%s:%d" % (hosts.entry(i)["private_ip"], port + i) for i in which]
    (outdir / "addrbook.json").write_text(json.dumps(book, indent=1) + "\n")
    keys = outdir / "keys"
    subprocess.run([args.keygen, "--num", str(nodes), "--outdir", str(keys)],
                   check=True, stdout=subprocess.DEVNULL)
    pub = (keys / "pub.json").read_bytes()

    emit("%s: %d nodes, %s, %s, ports %d.., %s"
         % (name, nodes,
            "closed loop" if workload == "pay"
            else "%g writes a second a node" % args.kv_rate,
            "a pool of %d threads a node" % pool if pool else "serial",
            port, elapsed(args.seconds)))
    if profiled:
        emit("%s: profiled (--profile): node<i>.prof, heap<i>.prof, "
             "alloc<i>.prof; not counted among the trials" % name)

    def provision(i):
        hosts.run(i, "rm -rf %s && mkdir -p %s/keys && cat > %s/addrbook.json"
                     % (rdir, rdir, rdir), stdin=json.dumps(book).encode())
        hosts.run(i, "cat > %s/keys/pub.json" % rdir, stdin=pub)
        hosts.run(i, "umask 077 && cat > %s/keys/node%d.key" % (rdir, i),
                  stdin=(keys / ("node%d.key" % i)).read_bytes())

    hosts.each(which, provision)

    flags = [
        "--addrbook", "addrbook.json", "--pubkeys", "keys/pub.json",
        "--timeout", str(args.seconds),
        "--cduration", str(args.cduration), "--vduration0", str(args.vduration0),
        "--capacity", str(capacity), "--allotment", str(args.allotment),
        "--period", str(period), "--window", str(log_window),
        "--outdir", ".",
    ]
    if workload == "pay":
        flags += ["--pay", "--nsamples", str(PAY_NSAMPLES)]
    else:
        flags += ["--nsamples", str(int(math.ceil(args.kv_rate * args.seconds))),
                  "--rate", "%g" % args.kv_rate]
    if pool:
        flags += ["--pool", str(pool)]
    if profiled:
        flags.append("--profile")

    def fetch(i):
        try:
            data = hosts.run(i, "cd %s && tar czf - node%d.* heap%d.* alloc%d.* "
                                "2>/dev/null" % (rdir, i, i, i),
                             check=False, binary=True, timeout=120)
        except subprocess.TimeoutExpired:
            return
        if data:
            subprocess.run(["tar", "xzf", "-", "-C", str(outdir)], input=data,
                           stderr=subprocess.DEVNULL)

    procs = {}
    started = time.time()
    for i in which:
        timed = ("/usr/bin/time -f '%%e %%U %%S %%M' -o node%d.time " % i
                 if info[i]["has_time"] else "")
        command = (
            "cd %s && echo $$ > node%d.pid && exec timeout -s KILL %d %s"
            "$HOME/%s/lib/%s --library-path $HOME/%s/lib $HOME/%s/server "
            "--id %d --key keys/node%d.key %s > node%d.out 2> node%d.err"
            % (rdir, i, args.seconds + args.grace, timed,
               home, args.loader, home, home, i, i,
               " ".join(shlex.quote(f) for f in flags), i, i))
        log = open(outdir / ("ssh%d.log" % i), "wb")
        procs[i] = (subprocess.Popen(hosts.ssh_argv(i, command),
                                     stdin=subprocess.DEVNULL, stdout=log,
                                     stderr=subprocess.STDOUT), log)
    pinners = start_pinning(args, hosts, which, rdir)

    deadline = started + args.seconds + args.grace + 30
    codes = {}
    killed = set()
    last_fetch = time.time()
    while len(codes) < len(procs):
        for i, (proc, log) in procs.items():
            if i not in codes and proc.poll() is not None:
                codes[i] = proc.returncode
                log.close()
        if time.time() > deadline:
            for i, (proc, log) in procs.items():
                if i not in codes:
                    proc.kill()
                    codes[i] = proc.wait()
                    killed.add(i)
                    log.close()
            break
        if args.fetch_every and time.time() - last_fetch >= args.fetch_every:
            hosts.each([i for i in which if i not in codes], fetch)
            last_fetch = time.time()
        time.sleep(1)
    if killed:
        cleanup(hosts, sorted(killed))
    wall = time.time() - started
    stop_pinning(pinners)
    hosts.each(which, fetch)
    if not args.keep_remote:
        hosts.each(which, lambda i: hosts.run(i, "rm -rf %s" % rdir,
                                              check=False))

    rows = collect(args, point, name, outdir, which, codes, killed, wall,
                   capacity, period, log_window)
    if profiled:
        try:
            _, prow = leanprof.report_run(outdir)
            emit("%s: profile in %s: %s us a step, %s ms of protocol CPU an "
                 "op, %s allocations an op"
                 % (name, outdir / "profile.txt", prow.get("us_per_step", "-"),
                    prow.get("proto_cpu_ms_per_op", "-"),
                    prow.get("allocs_per_op", "-")))
        except Exception as e:
            emit("%s: could not read the profile back: %s" % (name, e))
    return rows

def pin_of(args, node_rows):
    if not args.pin:
        return ""
    unpinned = [r["node"] for r in node_rows
                if not r["pin"].startswith("pinned ")]
    return args.pin + (", unpinned on node%s" % ",".join(map(str, unpinned))
                       if unpinned else "")

def collect(args, point, name, outdir, which, codes, killed, wall,
            capacity, period, log_window):
    trial, workload, nodes, pool, profiled = point
    mode = "parallel" if pool else "serial"
    ident = {"run": name, "trial": trial, "profiled": int(profiled),
             "workload": workload, "mode": mode, "pool": pool, "nodes": nodes}
    node_rows = []
    latencies = []
    committed = offered = 0
    throughput = cpu_total = 0.0
    rss = []
    failed = bool(killed)
    rate_first = rate_last = 0.0
    lat_first, lat_last = [], []
    split = True
    buckets = {}
    partial = []
    for i in which:
        pairs = read_samples(outdir / ("node%d.dat" % i))
        ends = None
        if not (outdir / ("node%d.dat" % i)).exists():
            ends = commits_from_out(outdir / ("node%d.out" % i))
            partial.append(i)
        samples = sorted((end - start) / 1000.0 for start, end in pairs)
        first = min((start for start, _ in pairs), default=0)
        last = pairs[-1][1] if pairs else 0
        if ends:
            first, last = ends[0], ends[-1]
            for end in ends:
                b = int((end - first) / 1e6 // args.bucket)
                buckets.setdefault(b, [])
                buckets[b].append(None)
        span = (last - first) / 1e6 if last > first else 0.0
        parts = fifths(pairs)
        if parts:
            rate_first += parts[0]
            rate_last += parts[1]
            lat_first.extend(parts[2])
            lat_last.extend(parts[3])
        else:
            split = False
        for start, end in pairs:
            b = int((end - first) / 1e6 // args.bucket)
            buckets.setdefault(b, []).append((end - start) / 1000.0)
        n_off = parse_offered(outdir / ("node%d.out" % i), i)
        done = len(ends) if ends else len(samples)
        n_off = n_off if n_off is not None else done
        rate = done / span if span > 0 else 0.0
        timed = parse_time(outdir / ("node%d.time" % i))
        rc = codes.get(i, -1)
        note = "killed" if i in killed else status_of(rc)
        if ends is not None:
            note += ", no node%d.dat (commits from node%d.out)" % (i, i)
        if rc:
            failed = True
        committed += done
        offered += n_off
        latencies.extend(samples)
        throughput += rate
        if timed:
            cpu_total += timed[0]
            rss.append(timed[1])
        node_rows.append(dict(ident, **{
            "node": i, "host": i, "offered": n_off, "committed": done,
            "span_s": "%.3f" % span, "throughput_cps": "%.2f" % rate,
            "lat_mean_ms": "%.1f" % statistics.fmean(samples) if samples else "",
            "lat_p50_ms": "%.1f" % percentile(samples, 50) if samples else "",
            "lat_p99_ms": "%.1f" % percentile(samples, 99) if samples else "",
            "lat_max_ms": "%.1f" % samples[-1] if samples else "",
            "cpu_s": "%.2f" % timed[0] if timed else "",
            "maxrss_kb": timed[1] if timed else "",
            "status": note,
            "pin": parse_pin(outdir / ("node%d.pin" % i)) if args.pin else "",
        }))

    timeline = []
    for b in sorted(buckets):
        count = len(buckets[b])
        lats = sorted(v for v in buckets[b] if v is not None)
        if (b + 1) * args.bucket > args.seconds + args.bucket / 2:
            continue
        timeline.append(dict(ident, **{
            "t_s": b * args.bucket, "commits": count,
            "throughput_cps": "%.2f" % (count / args.bucket),
            "lat_mean_ms": "%.1f" % statistics.fmean(lats) if lats else "",
            "lat_p50_ms": "%.1f" % percentile(lats, 50) if lats else "",
            "lat_p99_ms": "%.1f" % percentile(lats, 99) if lats else "",
        }))

    latencies.sort()
    have_cpu = len(rss) == len(which)
    result = dict(ident, **{
        "kv_rate": args.kv_rate if workload == "kv" else "",
        "seconds": args.seconds, "capacity": capacity,
        "allotment": args.allotment, "period": period,
        "log_window": log_window, "wall_s": "%.1f" % wall,
        "offered": offered, "committed": committed,
        "commit_frac": "%.4f" % (committed / offered) if offered else "",
        "throughput_cps": "%.2f" % throughput,
        "win_throughput_cps": "%.2f" % (committed / args.seconds),
        "lat_mean_ms": "%.1f" % statistics.fmean(latencies) if latencies else "",
        "lat_p50_ms": "%.1f" % percentile(latencies, 50) if latencies else "",
        "lat_p90_ms": "%.1f" % percentile(latencies, 90) if latencies else "",
        "lat_p99_ms": "%.1f" % percentile(latencies, 99) if latencies else "",
        "lat_min_ms": "%.1f" % latencies[0] if latencies else "",
        "lat_max_ms": "%.1f" % latencies[-1] if latencies else "",
        "rate_first_cps": "%.2f" % rate_first if split else "",
        "rate_last_cps": "%.2f" % rate_last if split else "",
        "lat_first_ms": "%.1f" % statistics.fmean(lat_first) if split else "",
        "lat_last_ms": "%.1f" % statistics.fmean(lat_last) if split else "",
        "cpu_total_s": "%.2f" % cpu_total if have_cpu else "",
        "cpu_per_commit_ms": "%.3f" % (cpu_total * 1000 / committed)
        if have_cpu and committed else "",
        "maxrss_mean_kb": int(statistics.fmean(rss)) if have_cpu else "",
        "maxrss_max_kb": max(rss) if have_cpu else "",
        "killed": len(killed), "failed": int(failed),
        "pin": pin_of(args, node_rows),
    })
    events, counts = run_events(ident, outdir, which)
    result.update(counts)
    emit("%s: %d committed of %d offered in %s, %s ops/s (first fifth %s, "
         "last %s), mean %s ms, p99 %s ms%s"
         % (name, committed, offered, elapsed(wall), result["throughput_cps"],
            result["rate_first_cps"] or "-", result["rate_last_cps"] or "-",
            result["lat_mean_ms"] or "-", result["lat_p99_ms"] or "-",
            ", FAILED (%s)" % ", ".join("node%d %s" % (r["node"], r["status"])
                                        for r in node_rows
                                        if r["status"] != "exit 0")
            if failed else ""))
    if counts["epoch_changes"] or counts["conn_lost"] or counts["conn_opened"]:
        emit("%s: during the run, %d epoch changes (to epoch %s), %d "
             "connections lost, %d opened, %d recovered"
             % (name, counts["epoch_changes"], counts["max_epoch"],
                counts["conn_lost"], counts["conn_opened"],
                counts["conn_recovered"]))
        for r in [r for r in events if r["phase"] == "run"][:20]:
            emit("  node%s +%ss %s %s" % (r["node"], r["t_s"], r["kind"],
                                          r["detail"]))
    if args.pin:
        emit("%s: pinning %s" % (name, "; ".join(
            "node%d %s" % (r["node"], r["pin"] or "no node%d.pin" % r["node"])
            for r in node_rows)))
    if partial:
        emit("%s: nodes %s left no .dat; their commits are counted from what "
             "was downloaded of their .out, without latencies"
             % (name, ", ".join(map(str, partial))))
    return result, node_rows, timeline, events

def spread(values, fmt="%.1f"):
    nums = []
    for v in values:
        try:
            nums.append(float(v))
        except (TypeError, ValueError):
            pass
    if not nums:
        return "-"
    mean = statistics.fmean(nums)
    if len(nums) == 1:
        return fmt % mean
    return ("%s +- %s [%s..%s]" % (fmt % mean, fmt % statistics.stdev(nums),
                                   fmt % min(nums), fmt % max(nums)))

def mean_of(rows, key):
    nums = [float(r[key]) for r in rows if r[key] not in ("", None)]
    return statistics.fmean(nums) if nums else None

def ends_of_run(timeline, run, span):
    rows = sorted((r for r in timeline if r["run"] == run),
                  key=lambda r: float(r["t_s"]))
    if len(rows) < 2:
        return None
    k = max(1, min(len(rows) // 2, int(round(span / args_bucket(rows)))))

    def part(rs):
        n = sum(int(r["commits"]) for r in rs)
        secs = len(rs) * args_bucket(rows)
        lat = [(int(r["commits"]), float(r["lat_mean_ms"])) for r in rs
               if r["lat_mean_ms"] != ""]
        w = sum(c for c, _ in lat)
        return n / secs, (sum(c * l for c, l in lat) / w if w else None)
    (t0, l0), (t1, l1) = part(rows[:k]), part(rows[-k:])
    return t0, t1, l0, l1

def args_bucket(rows):
    ts = sorted({float(r["t_s"]) for r in rows})
    return ts[1] - ts[0] if len(ts) > 1 else 1.0

def write_summary(args, results, hosts_info, sw, path, timeline=(),
                  events=None):
    profiled = [r for r in results if r["profiled"]]
    results = [r for r in results if not r["profiled"]]
    L = []
    L.append("pbft3 network benchmark: long continuous runs on remote hosts")
    L.append("")
    L.append("run %s, on hosts of %s" % (args.started, args.addrbook))
    L.append("")
    L.extend(screen_lines(getattr(args, "screen", None)))
    L.append("hosts (the healthy ones; node i runs on host i; a run of n nodes "
             "uses hosts 0..n-1):")
    for h in hosts_info:
        L.append("  host %d  %s  %s (ssh %s)%s" % (
            h["host"], h.get("instance_id") or "-", h["private_ip"],
            h["ssh_addr"], "  book %d" % h["book_index"]
            if "book_index" in h else ""))
        L.append("          %s, %s, %d cores (%s), %s MB, zone %s" % (
            h.get("instance_type") or "unknown type", h.get("arch"),
            h["cores"], h.get("cpu"), h.get("mem_mb"), h.get("zone") or "-"))
        L.append("          %s, kernel %s, host glibc %s%s" % (
            h.get("os"), h.get("kernel"), h.get("glibc"),
            "" if h["has_time"] else ", no /usr/bin/time (no CPU/RSS)"))
    L.append("")
    L.append("software:")
    L.append("  server        %s (sha256 %s..., stripped copy run)"
             % (sw["server"], sw["server_digest"]))
    L.append("  lean          %s" % (sw["lean"] or sw["lean_toolchain"]))
    L.append("  lake          %s" % sw["lake"])
    L.append("  source        %s on %s%s" % (sw["git_commit"][:12],
                                             sw["git_branch"],
                                             " (uncommitted changes)"
                                             if sw["git_dirty"] else ""))
    L.append("  dependencies  %s" % ", ".join(
        "%s %s" % kv for kv in sw["lake_dependencies"].items()))
    L.append("  C library     %s, bundled with its loader (%s)"
             % (sw["bundled_glibc"], ", ".join(sw["bundled_libraries"])))
    L.append("  crypto        %s, libcrypto %s" % (sw["openssl"],
                                                   sw["libcrypto"]))
    L.append("  built on      %s" % sw["build_host"])
    L.append("")
    L.append("configuration:")
    L.append("  each run      %ds, %d trials of each configuration, "
             "trials outermost" % (args.seconds, args.trials))
    L.append("  pay           closed loop: a node's next payment once its "
             "last is notified")
    L.append("  kv            open loop: %g writes a second a node, steadily"
             % args.kv_rate)
    L.append("  modes         %s" % ", ".join(
        "parallel, a pool of %d threads a node" % args.pool
        if m == "parallel" else "serial" for m in args.modes))
    if args.pin:
        L.append("  pinning       the protocol thread on CPU %s, every other "
                 "thread off its core" % ("%d" % args.pin_cpu
                                          if args.pin_cpu >= 0
                                          else "<the last core's first>"))
    L.append("  client retry  %dms, request timer %dms at epoch 0"
             % (args.cduration, args.vduration0))
    L.append("  admission     allotment %d, capacity %s" % (
        args.allotment, args.capacity or "allotment * n + 1"))
    L.append("  checkpoints   %s" % ", ".join(
        "n%d: period %d, window %d" % ((n,) + checkpoints(args, n))
        for n in args.nodes))
    L.append("")
    L.append("throughput is the cluster's commit rate while it worked, ops/s;")
    L.append("first and last are each node's rate over the first and the last "
             "fifth of its")
    L.append("own commits, summed, lat 1st and lat last those commits' mean "
             "latency (the")
    L.append("nodes' fifths cover different stretches of time where their "
             "rates differ).")
    L.append("\"over the run\" is the timeline's first minute against its "
             "last: the whole")
    L.append("cluster's commits a second, and their mean latency, the mean of "
             "the trials.")
    L.append("")
    for nodes in args.nodes:
        for workload in args.workloads:
            for mode in args.modes:
                rows = [r for r in results if r["nodes"] == nodes
                        and r["workload"] == workload and r["mode"] == mode]
                if not rows:
                    continue
                L.append("%s, %d nodes, %s:" % (
                    "pay (closed loop)" if workload == "pay"
                    else "kv (open loop at %g/s a node)" % args.kv_rate,
                    nodes, mode))
                L.append("  %5s %9s %8s %9s %9s %9s %8s %8s %8s %8s %8s "
                         "%8s %8s  %s"
                         % ("trial", "committed", "frac", "through",
                            "first", "last", "mean ms", "p50 ms", "p99 ms",
                            "lat 1st", "lat last", "cpu/op", "maxrss",
                            "status"))
                for r in rows:
                    L.append("  %5d %9d %8s %9s %9s %9s %8s %8s %8s %8s %8s "
                             "%8s %8s  %s"
                             % (r["trial"], r["committed"],
                                r["commit_frac"] or "-",
                                r["throughput_cps"],
                                r["rate_first_cps"] or "-",
                                r["rate_last_cps"] or "-",
                                r["lat_mean_ms"] or "-", r["lat_p50_ms"] or "-",
                                r["lat_p99_ms"] or "-",
                                r["lat_first_ms"] or "-",
                                r["lat_last_ms"] or "-",
                                r["cpu_per_commit_ms"] or "-",
                                "%d MB" % (r["maxrss_max_kb"] // 1024)
                                if r["maxrss_max_kb"] != "" else "-",
                                "FAILED" if r["failed"] else "ok"))
                if events is not None:
                    def total(key):
                        return sum(int(r.get(key) or 0) for r in rows)
                    L.append("  events        %d epoch changes, %d connections "
                             "lost, %d opened, %d recovered, during the runs"
                             % (total("epoch_changes"), total("conn_lost"),
                                total("conn_opened"), total("conn_recovered")))
                L.append("  throughput    %s ops/s" % spread(
                    r["throughput_cps"] for r in rows))
                L.append("  latency       mean %s ms, p99 %s ms" % (
                    spread(r["lat_mean_ms"] for r in rows),
                    spread(r["lat_p99_ms"] for r in rows)))
                ends = [e for e in (ends_of_run(timeline, r["run"], 60)
                                    for r in rows) if e and None not in e]
                if ends:
                    f, l, lf, ll = (statistics.fmean(e[k] for e in ends)
                                    for k in range(4))
                    L.append("  over the run  throughput %.1f -> %.1f ops/s "
                             "(%+.1f%%), mean latency %.1f -> %.1f ms (%+.1f%%)"
                             ", first minute to last"
                             % (f, l, 100 * (l / f - 1), lf, ll,
                                100 * (ll / lf - 1)))
                L.append("")
            s = [r for r in results if r["nodes"] == nodes
                 and r["workload"] == workload and r["mode"] == "serial"]
            p = [r for r in results if r["nodes"] == nodes
                 and r["workload"] == workload and r["mode"] == "parallel"]
            if s and p:
                def rel(key):
                    a, b = mean_of(p, key), mean_of(s, key)
                    return "%.2f" % (a / b) if a and b else "-"
                L.append("%s, %d nodes, parallel / serial (means of the trials): "
                         "throughput %s, mean latency %s, p99 %s, cpu/op %s"
                         % (workload, nodes, rel("throughput_cps"),
                            rel("lat_mean_ms"), rel("lat_p99_ms"),
                            rel("cpu_per_commit_ms")))
                L.append("")
    if events is None:
        L.append("events: none recorded (the server that ran printed no event "
                 "lines)")
        L.append("")
    else:
        during = [e for e in events if e["phase"] == "run"]
        L.append("events during the runs (once every node is set up, before "
                 "the first one stops):")
        L.append("  epoch changes and connections opened, closed or lost; "
                 "t is seconds after")
        L.append("  that node's setup.  The server never redials, so a lost "
                 "outbound connection")
        L.append("  stays lost.")
        if not during:
            L.append("  none: no epoch changed and no connection failed in any "
                     "run")
        for e in during[:60]:
            L.append("  %-16s node%s t=%8s  %-15s %s%s" % (
                e["run"], e["node"], e["t_s"], e["kind"],
                "peer node%s " % e["peer"] if e["peer"] != "" else "",
                e["detail"]))
        if len(during) > 60:
            L.append("  ... and %d more (events.csv)" % (len(during) - 60))
        L.append("")
    for r in profiled:
        L.append("profiled run %s (--profile, not among the trials): %d "
                 "committed, %s ops/s, mean %s ms, p99 %s ms%s; its profiles "
                 "are in %s, read back in its profile.txt"
                 % (r["run"], r["committed"], r["throughput_cps"],
                    r["lat_mean_ms"] or "-", r["lat_p99_ms"] or "-",
                    ", FAILED" if r["failed"] else "",
                    pathlib.Path(args.outdir) / r["run"]))
        L.append("")
    bad = [r for r in results + profiled if r["failed"]]
    if bad:
        L.append("failed runs (a node was killed, exited nonzero, or ssh "
                 "failed): %s" % ", ".join(r["run"] for r in bad))
        L.append("")
    L.append(largest_f_line(sorted({r["nodes"] for r in results})))
    L.append("")
    L.append("plots: %s" % (pathlib.Path(args.outdir) / "plots" / "index.html"))
    text = "\n".join(L)
    path.write_text(text + "\n")
    return text

CONFIG_KEYS = ["outdir", "addrbook", "started", "nodes", "workloads", "modes",
               "pool", "trials", "seconds", "kv_rate", "bucket", "cduration",
               "vduration0", "allotment", "capacity", "period_per_node",
               "window_per_node", "period", "log_window", "pin", "pin_cpu"]
INT_FIELDS = {"trial", "profiled", "pool", "nodes", "node", "seconds",
              "capacity",
              "allotment", "period", "log_window", "offered", "committed",
              "maxrss_mean_kb", "maxrss_max_kb", "killed", "failed"}

def read_csv(path):
    with open(path, newline="") as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        for k in INT_FIELDS & r.keys():
            if r[k] != "":
                r[k] = int(r[k])
    return rows

def report(args):
    outdir = pathlib.Path(args.outdir)
    saved = json.loads((outdir / "config.json").read_text())
    for k in CONFIG_KEYS:
        if k != "outdir":
            setattr(args, k, saved.get(k, {"pin": "", "pin_cpu": -1}.get(k))
                    if k in ("pin", "pin_cpu") else saved[k])
    results = read_csv(outdir / "results.csv")
    timeline = read_csv(outdir / "timeline.csv")
    events = []
    for r in results:
        ident = {k: r[k] for k in ("run", "trial", "profiled", "workload",
                                   "mode", "pool", "nodes")}
        rows, counts = run_events(ident, outdir / r["run"], range(r["nodes"]))
        events.extend(rows)
        r.update(counts)
    if events:
        with open(outdir / "events.csv", "w", newline="") as f:
            w = csv.DictWriter(f, EVENT_FIELDS)
            w.writeheader()
            w.writerows(events)
        events = read_csv(outdir / "events.csv")
    else:
        events = None
    screened = outdir / "screen.json"
    args.screen = (json.loads(screened.read_text()) if screened.exists()
                   else None)
    info = json.loads((outdir / "hosts.json").read_text())
    sw = json.loads((outdir / "software.json").read_text())
    print(write_summary(args, results, info, sw, outdir / "summary.txt",
                        timeline, events))
    netplot.plot(outdir)

def shutdown(hosts, which):
    emit("powering off hosts %s" % ", ".join(
        "%d (%s)" % (i, hosts.name(i)) for i in which))
    hosts.each(which, lambda i: hosts.run(
        i, "sudo -n poweroff || sudo -n shutdown -h now", check=False,
        timeout=60))

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--outdir", default="bench/net")
    p.add_argument("--server", default=".lake/build/bin/server")
    p.add_argument("--keygen", default="../framework/.lake/build/bin/keygen",
                   help="the key generator (the framework's keygen), run "
                        "here once a run for its nodes' keys")
    p.add_argument("--addrbook", default="../addrbook.json")
    p.add_argument("--ssh-key", default=os.environ.get("NB_SSH_KEY") or os.path.expanduser("~/.ssh/consensus-key.pem"))
    p.add_argument("--ssh-user", default=os.environ.get("NB_SSH_USER") or "ec2-user")
    p.add_argument("--nodes", nargs="*", default=[],
                   help="cluster sizes, each 3f+1; by default every one the "
                        "healthy hosts hold")
    p.add_argument("--screen-reps", type=int, default=3,
                   help="timings of the screening loop a host (its best "
                        "counts)")
    p.add_argument("--screen-tolerance", type=float, default=0.10,
                   help="how far over the median of the hosts' best timings "
                        "a host may be and still be benchmarked on")
    p.add_argument("--no-screen", action="store_true",
                   help="benchmark on every host of the book, unscreened")
    p.add_argument("--workloads", nargs="+", default=list(WORKLOADS))
    p.add_argument("--modes", nargs="+", default=list(MODES))
    p.add_argument("--pool", type=int, default=0,
                   help="threads a node in a parallel run; 0: the smallest "
                        "host's cores")
    p.add_argument("--trials", type=int, default=3)
    p.add_argument("--seconds", type=int, default=300)
    p.add_argument("--kv-rate", type=float, default=25,
                   help="writes a second a node in the open loop")
    p.add_argument("--bucket", type=float, default=10,
                   help="seconds a point of the timeline")
    p.add_argument("--fetch-every", type=int, default=30,
                   help="seconds between downloads of what a running node has "
                        "written; 0 downloads only at the end")
    p.add_argument("--profile-run", default="",
                   help="<workload>-<mode>, several separated by spaces or "
                        "commas, or all (every configuration): one more run "
                        "of each, after the trials, with the server's "
                        "--profile, kept out of the trials' statistics")
    p.add_argument("--pin", choices=["", "protocol"], default="",
                   help="'protocol': keep each node's protocol thread on a "
                        "CPU of its own, its core's other hyperthreads idle "
                        "(default: no pinning)")
    p.add_argument("--pin-cpu", type=int, default=-1,
                   help="the CPU --pin puts the protocol thread on (default: "
                        "the first thread of the host's last core)")
    p.add_argument("--port", type=int, default=19000)
    p.add_argument("--cduration", type=int, default=1000)
    p.add_argument("--vduration0", type=int, default=100000)
    p.add_argument("--allotment", type=int, default=16)
    p.add_argument("--capacity", type=int, default=0)
    p.add_argument("--period-per-node", type=int, default=32)
    p.add_argument("--window-per-node", type=int, default=64)
    p.add_argument("--period", type=int, default=0)
    p.add_argument("--window", dest="log_window", type=int, default=0)
    p.add_argument("--grace", type=int, default=60)
    p.add_argument("--keep-remote", action="store_true",
                   help="leave each run's files on the hosts")
    p.add_argument("--shutdown", action="store_true",
                   help="power the hosts off when the benchmark is over")
    p.add_argument("--shutdown-only", action="store_true",
                   help="power the hosts off and do nothing else")
    p.add_argument("--report-only", action="store_true",
                   help="write summary.txt and the plots again from what "
                        "--outdir holds, and run nothing")
    p.add_argument("--dry-run", action="store_true")
    args = p.parse_args()

    if args.report_only:
        report(args)
        return 0
    names = localbench.names
    args.workloads = names(args.workloads)
    args.modes = names(args.modes)
    args.nodes = localbench.numbers(args.nodes)
    try:
        book = json.loads(pathlib.Path(args.addrbook).read_text())
    except (OSError, ValueError) as e:
        sys.exit("netbench: address book %s: %s" % (args.addrbook, e))
    if not isinstance(book, list) or not all(
            isinstance(e, dict) and e.get("private_ip") for e in book):
        sys.exit("netbench: %s is not a list of records with a private_ip"
                 % args.addrbook)
    args.requested_nodes = list(args.nodes)
    if not args.shutdown_only:
        if len(book) < 4:
            sys.exit("netbench: %s lists %d hosts; a cluster needs 4"
                     % (args.addrbook, len(book)))
        for n in args.nodes:
            if n < 4 or n % 3 != 1:
                sys.exit("netbench: %d nodes is not 3f+1 for an f >= 1" % n)
            if n > len(book):
                sys.exit("netbench: %d nodes, but %s lists %d hosts"
                         % (n, args.addrbook, len(book)))
        for w in args.workloads:
            if w not in WORKLOADS:
                sys.exit("netbench: unknown workload %r" % w)
        for m in args.modes:
            if m not in MODES:
                sys.exit("netbench: unknown mode %r" % m)
        names = args.profile_run.replace(",", " ").split()
        if names == ["all"]:
            names = ["%s-%s" % (w, m) for w in args.workloads
                     for m in args.modes]
        args.profile_run = []
        for name in names:
            workload, _, mode = name.partition("-")
            if workload not in WORKLOADS or mode not in MODES:
                sys.exit("netbench: --profile-run %r is not <workload>-<mode>, "
                         "e.g. kv-parallel" % name)
            args.profile_run.append((workload, mode))
        if args.trials < 0 or args.seconds < 1 or args.kv_rate <= 0:
            sys.exit("netbench: need positive --seconds, --kv-rate and "
                     "--trials (0 with --profile-run: profiled runs only)")
        if args.trials == 0 and not args.profile_run:
            sys.exit("netbench: --trials 0 runs nothing without --profile-run")
        if args.screen_reps < 1 or args.screen_tolerance < 0:
            sys.exit("netbench: need positive --screen-reps, and "
                     "--screen-tolerance >= 0")
    if not os.path.exists(args.ssh_key):
        sys.exit("netbench: no ssh key at %s" % args.ssh_key)
    if not (args.shutdown_only or args.dry_run):
        if not os.access(args.keygen, os.X_OK):
            sys.exit("netbench: --keygen %s is not an executable binary "
                     "(make keygen builds it)" % args.keygen)
        args.keygen = os.path.abspath(args.keygen)

    hosts = Hosts(args, book)
    try:
        if args.shutdown_only:
            shutdown(hosts, list(range(len(book))))
            return 0
        return bench(args, hosts, book)
    finally:
        hosts.close()

def screen_hosts(args, hosts, book, outdir):
    if args.no_screen:
        rec = {"skipped": True, "hosts": [
            {"book_index": i, "instance_id": e.get("instance_id", ""),
             "private_ip": e["private_ip"],
             "ssh_addr": e.get("public_ip") or e["private_ip"],
             "healthy": True, "reason": "not screened"}
            for i, e in enumerate(book)]}
        emit("not screening the hosts (--no-screen): all %d are used"
             % len(book))
    else:
        emit("screening the %d hosts of %s: %d timings of a CPU loop each, "
             "all at once; slow is %.0f%% over the median"
             % (len(book), args.addrbook, args.screen_reps,
                100 * args.screen_tolerance))
        rec = screen(args, hosts)
        for h in rec["hosts"]:
            emit("  host %s (%s): %s  %s" % (
                h["ssh_addr"], h["instance_id"] or h["private_ip"],
                " ".join("%d" % t for t in h["times_ms"]) + " ms"
                if h["times_ms"] else "-",
                "ok (%+.1f%%)" % (100 * h["over_median"]) if h["healthy"]
                else "LEFT OUT, " + h["reason"]))
    kept = [h["book_index"] for h in rec["hosts"] if h["healthy"]]
    hosts.use(kept)
    rec["healthy"] = len(kept)
    rec["left_out"] = len(book) - len(kept)
    if args.dry_run:
        return rec
    (outdir / "screen.json").write_text(json.dumps(rec, indent=1) + "\n")
    (outdir / "healthy-addrbook.json").write_text(
        json.dumps([book[i] for i in kept], indent=2) + "\n")
    emit("%d of %d hosts healthy; their book: %s"
         % (len(kept), len(book), outdir / "healthy-addrbook.json"))
    return rec

def screen_lines(rec):
    if rec is None:
        return []
    L = []
    if rec.get("skipped"):
        L.append("screening: skipped (--no-screen); every host of the book "
                 "used")
        L.append("")
        return L
    L.append("screening: %d timings a host of a CPU loop (%d awk iterations), "
             "all hosts at once;" % (rec["reps"], rec["loop"]))
    L.append("  a host is left out when its best is more than %.0f%% over the "
             "median of the hosts' best (%s ms)"
             % (100 * rec["tolerance"], rec["median_ms"]))
    L.append("  or when it does not answer.  %d of %d hosts kept "
             "(healthy-addrbook.json)."
             % (rec["healthy"], len(rec["hosts"])))
    for h in rec["hosts"]:
        L.append("  book %2d  %-19s %-15s %-22s %s" % (
            h["book_index"], h["instance_id"] or "-", h["private_ip"],
            " ".join(map(str, h["times_ms"])) + " ms" if h["times_ms"]
            else "-",
            "kept (%+.1f%%)" % (100 * h["over_median"]) if h["healthy"]
            else "LEFT OUT: " + h["reason"]))
    L.append("")
    return L

def largest_f_line(nodes):
    if not nodes:
        return ("fewer than 4 healthy hosts in the address book: no cluster "
                "of 3f+1 to run")
    return ("largest f benchmarked: f = %d (%d nodes); sizes run: %s"
            % ((max(nodes) - 1) // 3, max(nodes),
               ", ".join("%d (f = %d)" % (n, (n - 1) // 3) for n in nodes)))

def bench(args, hosts, book):
    outdir = pathlib.Path(args.outdir)
    if args.dry_run:
        if not args.no_screen:
            emit("--dry-run: assuming every host healthy (no screening)")
            args.no_screen = True
    else:
        outdir.mkdir(parents=True, exist_ok=True)
    args.started = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S %Z").strip()
    args.screen = screen_hosts(args, hosts, book, outdir)
    healthy = args.screen["healthy"]
    args.nodes = sizes_for(args, healthy)
    skipped = [n for n in args.requested_nodes if n > healthy]
    if skipped:
        emit("skipping %s nodes: only %d healthy hosts"
             % (", ".join(map(str, skipped)), healthy))
    if not args.nodes:
        emit(largest_f_line(args.nodes))
        (outdir / "summary.txt").write_text(
            "\n".join(screen_lines(args.screen) + [largest_f_line([])]) + "\n")
        if args.shutdown:
            hosts.use(range(len(book)))
            shutdown(hosts, list(range(len(book))))
        return 1
    which = list(range(max(args.nodes)))
    points = []
    for trial in range(1, args.trials + 1):
        for nodes in args.nodes:
            for workload in args.workloads:
                for mode in args.modes:
                    points.append((trial, workload, nodes, mode, False))
    for workload, mode in args.profile_run:
        points.append((0, workload, max(args.nodes), mode, True))
    per_run = args.seconds + 15
    emit("%d runs of %ds on %d hosts of %s, about %s"
         % (len(points), args.seconds, len(which), args.addrbook,
            elapsed(len(points) * per_run)))
    if args.dry_run:
        for index, (trial, workload, nodes, mode, prof) in enumerate(points):
            emit("  %s: ports %d.." % (run_name(workload, nodes,
                                                mode == "parallel", trial,
                                                prof),
                                       args.port + (index * PORT_STRIDE)
                                       % PORT_SPAN))
        return 0

    emit("probing hosts %s" % ", ".join(hosts.addr(i) for i in which))
    info = hosts.each(which, lambda i: probe(hosts, i))
    for h in info:
        emit("  host %d: %s, %s, %d cores, %s MB, %s, kernel %s"
             % (h["host"], h.get("instance_type") or "?", h.get("arch"),
                h["cores"], h.get("mem_mb"), h.get("os"), h.get("kernel")))
    (outdir / "hosts.json").write_text(json.dumps(info, indent=1) + "\n")
    if not args.pool:
        args.pool = min(h["cores"] for h in info) or 2

    digest, loader, libs, tgz = bundle(args, outdir / "bundle")
    args.digest, args.loader = digest, loader
    sw = software(args, digest, libs, loader)
    (outdir / "software.json").write_text(json.dumps(sw, indent=1) + "\n")
    emit("server %s (%s), bundled with %s" % (digest, sw["lean"].split(",")[0],
                                               ", ".join(libs)))
    cleanup(hosts, which)
    states = deploy(hosts, which, digest, loader, tgz)
    emit("deployed: %s" % ", ".join("host %d %s" % (i, s)
                                     for i, s in zip(which, states)))
    shutil.rmtree(outdir / "bundle", ignore_errors=True)
    tgz.unlink()

    (outdir / "config.json").write_text(json.dumps(
        {k: getattr(args, k) for k in CONFIG_KEYS}, indent=1) + "\n")
    results = []
    started = time.time()
    with open(outdir / "results.csv", "w", newline="") as rf, \
            open(outdir / "by-node.csv", "w", newline="") as nf, \
            open(outdir / "timeline.csv", "w", newline="") as tf, \
            open(outdir / "events.csv", "w", newline="") as ef:
        rcsv = csv.DictWriter(rf, RESULT_FIELDS)
        ncsv = csv.DictWriter(nf, NODE_FIELDS)
        tcsv = csv.DictWriter(tf, TIMELINE_FIELDS)
        ecsv = csv.DictWriter(ef, EVENT_FIELDS)
        for w in (rcsv, ncsv, tcsv, ecsv):
            w.writeheader()
        try:
            for index, (trial, workload, nodes, mode, prof) in enumerate(
                    points):
                emit()
                emit("run %d of %d, %s elapsed" % (index + 1, len(points),
                                                   elapsed(time.time() - started)))
                pool = args.pool if mode == "parallel" else 0
                result, node_rows, timeline, events = run_one(
                    args, hosts, info, (trial, workload, nodes, pool, prof),
                    index)
                results.append(result)
                rcsv.writerow(result)
                ncsv.writerows(node_rows)
                tcsv.writerows(timeline)
                ecsv.writerows(events)
                for f in (rf, nf, tf, ef):
                    f.flush()
        except KeyboardInterrupt:
            emit("interrupted; stopping the nodes and reporting what finished")
            cleanup(hosts, which)
            args.shutdown = False

    emit()
    report(args)
    emit("benchmarked %d runs in %s; results in %s"
         % (len(results), elapsed(time.time() - started), outdir))
    emit(largest_f_line(sorted({r["nodes"] for r in results})))
    if args.shutdown:
        hosts.use(range(len(book)))
        shutdown(hosts, list(range(len(book))))
    else:
        emit("the hosts are still up: make netbench-shutdown in pbft/ powers them off")
    return 1 if any(r["failed"] for r in results) else 0

if __name__ == "__main__":
    sys.exit(main())
