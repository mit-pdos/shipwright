#!/usr/bin/env python3

import argparse, json, os, pathlib, shlex, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

REMOTE = r'''
set -u
D=$HOME/sideprof; rm -rf $D; mkdir -p $D; cd $D
PAT=%(pat)s
# the process itself, not a shell whose command line names it (bsbench's bash -c wrapper)
pick() { for p in $(pgrep -f "$PAT"); do c=$(cat /proc/$p/comm 2>/dev/null); \
  case "$c" in bash|sh|setsid|python3) ;; *) echo $p; return;; esac; done; }
for i in $(seq 1 900); do P=$(pick); [ -n "$P" ] && break; sleep 1; done
[ -z "${P:-}" ] && { echo noproc > status; exit 0; }
echo $P > pid
sleep %(delay)s
snap() { for t in /proc/$P/task/*; do tid=${t##*/}; st=$(cat $t/stat 2>/dev/null) || continue; \
  rest=${st##*) }; set -- $rest; echo "$tid $(cat $t/comm 2>/dev/null | tr ' ' _) ${12} ${13}"; done; }
cat /proc/net/dev > netdev0; head -1 /proc/stat > stat0; date +%%s.%%N > t0
snap > threads0
%(perf)s
J=$(dirname $(readlink -f /proc/$P/exe))/jstack
if [ "%(kind)s" = java ] && [ -x "$J" ]; then
  end=$(( $(date +%%s) + %(secs)s )); n=0
  while [ $(date +%%s) -lt $end ]; do $J $P > js.$n 2>/dev/null; n=$((n+1)); sleep %(every)s; done
else
  sleep %(secs)s
fi
snap > threads1
cat /proc/net/dev > netdev1; head -1 /proc/stat > stat1; date +%%s.%%N > t1
wait
[ -f perf.data ] && gzip -f perf.data
echo done > status
'''

SSH_USER = "ec2-user"

def ssh(book, key, h, cmd, binary=False, timeout=None):
    ip = book[h]["public_ip"]
    r = subprocess.run(["ssh", "-o", "StrictHostKeyChecking=no", "-o", "ConnectTimeout=10", "-i", key,
                        SSH_USER + "@" + ip, cmd], capture_output=True, timeout=timeout)
    return r.stdout if binary else r.stdout.decode(errors="replace")

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--addrbook", required=True)
    p.add_argument("--ssh-key", required=True)
    p.add_argument("--ssh-user", default=os.environ.get("NB_SSH_USER") or "ec2-user")
    p.add_argument("--hosts", type=int, nargs="+", default=[0, 1, 2, 3])
    p.add_argument("--kind", choices=["java", "ours"], required=True)
    p.add_argument("--delay", type=float, default=90)
    p.add_argument("--seconds", type=int, default=30)
    p.add_argument("--jstack-every", type=float, default=0.5)
    p.add_argument("--perf", action="store_true")
    p.add_argument("--perf-freq", type=int, default=499)
    p.add_argument("--outdir", required=True)
    a = p.parse_args()
    global SSH_USER
    SSH_USER = a.ssh_user
    book = json.load(open(a.addrbook))
    import perfcalib
    pats = {h: "[T]hroughputLatencyServer" if a.kind == "java" else perfcalib.PROC_PATTERN % h
            for h in a.hosts}
    perf = ("(perf record -F %d -g -p $P -o perf.data -- sleep %d > perf.log 2>&1) &"
            % (a.perf_freq, a.seconds)) if a.perf else ""
    scripts = {h: REMOTE % {"pat": shlex.quote(pats[h]), "delay": a.delay, "secs": a.seconds,
                       "every": a.jstack_every, "kind": a.kind, "perf": perf} for h in a.hosts}
    out = pathlib.Path(a.outdir)

    def one(h):
        ssh(book, a.ssh_key, h, "bash -c %s" % shlex.quote(scripts[h]), timeout=900 + a.delay + a.seconds + 120)
        d = out / ("host%d" % h)
        d.mkdir(parents=True, exist_ok=True)
        data = ssh(book, a.ssh_key, h, "cd ~/sideprof && tar czf - .", binary=True, timeout=600)
        subprocess.run(["tar", "xzf", "-", "-C", str(d)], input=data)
        return h, (d / "status").read_text().strip() if (d / "status").exists() else "?"
    with ThreadPoolExecutor(len(a.hosts)) as ex:
        for h, st in ex.map(one, a.hosts):
            print("sideprof: host %d: %s" % (h, st), flush=True)

if __name__ == "__main__":
    main()
