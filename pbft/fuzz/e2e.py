#!/usr/bin/env python3

import argparse
import asyncio
import bisect
import json
import os
import random
import re
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PBFT = os.path.dirname(HERE)
NODE = os.path.join(PBFT, ".lake/build/bin/e2enode")
KEYGEN = os.path.join(PBFT, "../framework/.lake/build/bin/keygen")
SHIM_SRC = os.path.join(HERE, "redirect.c")
MIXES = ["crash", "pause", "net", "drops", "mixed"]
KINDS = ["frontend", "executor", "epochvote", "core", "preprepare", "prepare",
         "commit", "log"]
U64 = 1 << 64

def log(*a):
    print(*a, flush=True)

class Link:
    def __init__(self):
        self.delay = 0.0
        self.jitter = 0.0
        self.blocked = False
        self.drop = 0.0
        self.reorder = 0.0
        self.conns = set()

def rst(writer):
    try:
        sock = writer.get_extra_info("socket")
        if sock is not None:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER,
                            struct.pack("ii", 1, 0))
        writer.transport.abort()
    except Exception:
        pass

class Proxy:
    def __init__(self, n, book_port, pport, rng):
        self.n = n
        self.book_port = book_port
        self.pport = pport
        self.rng = rng
        self.links = {(i, j): Link() for i in range(n) for j in range(n)
                      if i != j}
        self.loop = asyncio.new_event_loop()
        self.servers = []
        self.bytes = 0
        self.frames_dropped = 0
        self.frames_reordered = 0
        self.ready = threading.Event()
        self.error = None
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()
        self.ready.wait(10)
        if self.error is not None or not self.ready.is_set():
            raise RuntimeError(f"the proxy did not start: {self.error}")

    def _run(self):
        asyncio.set_event_loop(self.loop)
        self.loop.set_exception_handler(lambda loop, ctx: None)
        try:
            self.loop.run_until_complete(self._start())
        except Exception as e:
            self.error = e
            self.ready.set()
            return
        self.ready.set()
        self.loop.run_forever()
        tasks = asyncio.all_tasks(self.loop)
        for t in tasks:
            t.cancel()
        self.loop.run_until_complete(
            asyncio.gather(*tasks, return_exceptions=True))
        self.loop.close()

    async def _start(self):
        for (i, j) in self.links:
            for host in ("127.0.0.1", "::1"):
                try:
                    s = await asyncio.start_server(
                        lambda r, w, i=i, j=j: self._conn(r, w, i, j),
                        host, self.pport(i, j), reuse_address=True)
                    self.servers.append(s)
                except OSError as e:
                    if host == "127.0.0.1":
                        raise
                    _ = e

    async def _conn(self, r, w, i, j):
        link = self.links[(i, j)]
        if link.blocked:
            rst(w)
            return
        try:
            ur, uw = await asyncio.open_connection("127.0.0.1",
                                                   self.book_port + j)
        except OSError:
            rst(w)
            return
        c = (w, uw)
        link.conns.add(c)
        try:
            await asyncio.gather(self._pump(r, uw, link, frames=True),
                                 self._pump(ur, w, link))
        except Exception:
            pass
        finally:
            link.conns.discard(c)
            rst(w)
            rst(uw)

    async def _pump(self, src, dst, link, frames=False):
        q = asyncio.Queue()

        async def writer():
            while True:
                t, data = await q.get()
                d = t - self.loop.time()
                if d > 0:
                    await asyncio.sleep(d)
                if data is None:
                    try:
                        dst.write_eof()
                    except Exception:
                        pass
                    return
                dst.write(data)
                await dst.drain()

        wt = asyncio.ensure_future(writer())
        last = 0.0
        buf = bytearray()
        nframes = 0
        held = None
        try:
            while True:
                data = await src.read(65536)
                now = self.loop.time()
                t = now + link.delay
                if link.jitter > 0:
                    t += self.rng.random() * link.jitter
                last = max(last, t)
                if not data:
                    if frames:
                        out = bytes(buf) + (held or b"")
                        if out:
                            q.put_nowait((last, out))
                    q.put_nowait((last, None))
                    break
                self.bytes += len(data)
                if not frames:
                    q.put_nowait((last, data))
                    continue
                buf += data
                out = bytearray()
                while len(buf) >= 4:
                    size = int.from_bytes(buf[:4], "big")
                    if len(buf) < 4 + size:
                        break
                    fr = bytes(buf[:4 + size])
                    del buf[:4 + size]
                    nframes += 1
                    if nframes > 1 and link.drop > 0 and \
                            self.rng.random() < link.drop:
                        self.frames_dropped += 1
                        continue
                    if nframes > 1 and held is None and link.reorder > 0 and \
                            self.rng.random() < link.reorder:
                        held = fr
                        self.frames_reordered += 1
                        continue
                    out += fr
                    if held is not None:
                        out += held
                        held = None
                if held is not None and link.reorder == 0:
                    out += held
                    held = None
                if out:
                    q.put_nowait((last, bytes(out)))
            await wt
        finally:
            wt.cancel()

    def call(self, f, *a):
        self.loop.call_soon_threadsafe(f, *a)

    def _reset(self, i, j):
        for (w, uw) in list(self.links[(i, j)].conns):
            rst(w)
            rst(uw)

    def reset(self, i, j):
        self.call(self._reset, i, j)

    def _set(self, i, j, **kw):
        link = self.links[(i, j)]
        for k, v in kw.items():
            setattr(link, k, v)
        if kw.get("blocked"):
            self._reset(i, j)

    def set(self, i, j, **kw):
        self.call(lambda: self._set(i, j, **kw))

    def close(self):
        def stop():
            for s in self.servers:
                s.close()
            for link in self.links.values():
                for (w, uw) in list(link.conns):
                    rst(w)
                    rst(uw)
            self.loop.stop()
        self.call(stop)
        self.thread.join(5)

REPLICA_STRATEGIES = ["mutate", "twins", "drop", "inject", "hold", "mixed",
                      "mute"]
CLIENT_STRATEGIES = ["mutate", "twins", "inject", "drop", "hold", "mixed"]

def byz_plan(rng, client):
    kinds = CLIENT_STRATEGIES if client else REPLICA_STRATEGIES
    s = rng.choice(kinds)
    env = {}
    if s == "mutate":
        env["E2E_BYZ"] = rng.choice([5, 20, 50])
    elif s == "twins":
        env["E2E_BYZ_TWINS"] = 1
    elif s == "drop":
        if client:
            env["E2E_BYZ_DROPDEST"] = rng.choice([25, 50, 75])
        else:
            ks = rng.sample(KINDS, rng.randint(1, 3))
            env["E2E_BYZ_DROPKINDS"] = ",".join(ks)
            env["E2E_BYZ_DROPDEST"] = rng.choice([0, 0, 30, 60])
        env["E2E_BYZ_DROP"] = rng.choice([0, 10, 30])
    elif s == "inject":
        env["E2E_BYZ_INJECT"] = rng.choice([10, 30, 60, 100])
    elif s == "hold":
        env["E2E_BYZ_HOLD"] = rng.choice([10, 30, 60])
    elif s == "mute":
        env["E2E_BYZ_DROP"] = 100
    else:
        env["E2E_BYZ"] = rng.choice([0, 5, 10])
        env["E2E_BYZ_INJECT"] = rng.choice([10, 30])
        env["E2E_BYZ_HOLD"] = rng.choice([0, 10, 20])
        env["E2E_BYZ_DROP"] = rng.choice([0, 5, 10])
        if not client and rng.random() < 0.5:
            env["E2E_BYZ_DROPKINDS"] = rng.choice(KINDS)
        if rng.random() < 0.4:
            env["E2E_BYZ_TWINS"] = 1
    env = {k: str(v) for k, v in env.items() if v}
    return s, env

def config_of(seed, args):
    rng = random.Random(seed)
    mix = rng.choice(MIXES)
    clients = rng.choice([2, 2, 3])
    nrep = rng.choice([4, 4, 7])
    app = rng.choice(["kv", "pay"])
    if args.mix != "any":
        mix = args.mix
    if args.clients is not None:
        clients = args.clients
    if args.replicas != "any":
        nrep = int(args.replicas)
    if args.app != "any":
        app = args.app
    f = (nrep - 1) // 3
    c = {
        "seed": seed,
        "mix": mix,
        "app": app,
        "replicas": nrep,
        "f": f,
        "faulty_ranks": ([0] if rng.random() < 0.5 else []),
        "vduration0": rng.choice([500, 1000, 2000]),
        "cduration": rng.choice([300, 1000]),
        "period": rng.choice([4, 8, 16]),
        "ppspeculate": rng.choice([1, 1, 2, 4]),
        "reads": rng.choice([30, 50, 70]),
        "inflight": rng.choice([1, 2, 4, 8]),
        "gap": rng.choice([5, 20, 50]),
        "warm": 6,
        "fault": rng.randint(args.min_fault, args.max_fault),
        "live": args.live,
        "pool": rng.choice([0, 0, 2]),
    }
    others = [r for r in range(nrep) if r not in c["faulty_ranks"]]
    rng.shuffle(others)
    c["faulty_ranks"] = (c["faulty_ranks"] + others)[:f]
    byz = {}
    for k, r in enumerate(c["faulty_ranks"]):
        on = rng.random() < 0.6
        if args.byz == "none":
            on = False
        elif args.byz == "on" and k == 0:
            on = True
        plan = byz_plan(rng, False)
        if on:
            byz[str(r)] = plan
    c["byz_replicas"] = byz
    bc = rng.random() < 0.4
    if args.byz_client == "none":
        bc = False
    elif args.byz_client == "on":
        bc = True
    plan = byz_plan(rng, True)
    c["byz_client"] = plan if bc else None
    c["persist"] = rng.random() < 0.3 if not args.no_persist else False
    if args.persist:
        c["persist"] = True
    c["clients"] = clients + (1 if bc else 0)
    c["window"] = c["period"] * rng.choice([2, 3])
    c["allotment"] = 16
    n = nrep + c["clients"]
    c["capacity"] = 2 * c["allotment"] * n
    c["fault_seed"] = rng.randrange(1 << 30)
    return c

class Proc:
    def __init__(self, i, inc, popen, out, t0):
        self.i, self.inc, self.popen, self.out, self.t0 = i, inc, popen, out, t0
        self.killed = False
        self.stopped = False

class Cluster:
    def __init__(self, c, rundir, shim, base):
        self.c = c
        self.rundir = rundir
        self.shim = shim
        self.n = c["replicas"] + c["clients"]
        self.base = base
        self.procs = {}
        self.all = []
        self.events = open(os.path.join(rundir, "events.txt"), "w")
        self.t0 = time.monotonic()
        self.end = None
        self.byz_end = None

    def ev(self, s):
        t = time.monotonic() - self.t0
        self.events.write(f"{t:8.2f} {time.monotonic_ns()} {s}\n")
        self.events.flush()

    def epoch(self):
        e = 0
        for i in range(self.c["replicas"]):
            if i in self.c["byz_ids"]:
                continue
            try:
                with open(self.procs[i].out + ".out", "rb") as f:
                    f.seek(0, 2)
                    f.seek(max(0, f.tell() - 262144))
                    tail = f.read().decode(errors="replace")
            except OSError:
                continue
            for m in re.finditer(r"event epoch @ [^\n]* to=(\d+)", tail):
                e = max(e, int(m.group(1)))
        return e

    def leader(self):
        return self.c["by_rank"][self.epoch() % self.c["replicas"]]

    def pport(self, i, j):
        return self.base + self.n + i * self.n + j

    def start(self, i, inc):
        c = self.c
        left = max(5, int(self.end - time.monotonic()))
        redirect = ",".join(f"{self.base + j}:{self.pport(i, j)}"
                            for j in range(self.n) if j != i)
        env = dict(os.environ)
        env.update({
            "LD_PRELOAD": self.shim,
            "E2E_REDIRECT": redirect,
            "E2E_SEED": str(c["seed"]),
            "E2E_READS": str(c["reads"]),
            "E2E_INFLIGHT": str(c["inflight"]),
            "E2E_GAP_MS": str(c["gap"]),
            "E2E_SECONDS": str(max(1, left - 6)),
        })
        plan = c["byz_env"].get(str(i))
        if plan:
            env.update(plan)
            env["E2E_BYZ_SEED"] = str(c["fault_seed"] + 1000 * i + inc)
            if c["persist"]:
                env["E2E_BYZ_FOREVER"] = "1"
            else:
                env["E2E_BYZ_SECONDS"] = str(max(1, int(self.byz_end
                                                        - time.monotonic())))
        keys = os.path.join(self.rundir, "keys")
        cmd = [NODE, "--num", str(self.n), "--port", str(self.base),
               "--id", str(i), "--key", f"{keys}/node{i}.key",
               "--pubkeys", f"{keys}/pub.json", "--nsamples", "10000000",
               "--timeout", str(left), "--dialwait", "60",
               "--cduration", str(c["cduration"]),
               "--vduration0", str(c["vduration0"]),
               "--capacity", str(c["capacity"]),
               "--allotment", str(c["allotment"]),
               "--period", str(c["period"]), "--window", str(c["window"]),
               "--ppspeculate", str(c["ppspeculate"]),
               "--clients", str(c["clients"]), "--pool", str(c["pool"]),
               "--outdir", self.rundir]
        if c["app"] == "pay":
            cmd.append("--pay")
        out = os.path.join(self.rundir, f"n{i}.{inc}")
        with open(out + ".cmd", "w") as f:
            f.write(" ".join(f"{k}={v}" for k, v in env.items()
                             if k.startswith("E2E") or k == "LD_PRELOAD"))
            f.write(" " + " ".join(cmd) + "\n")
        p = subprocess.Popen(
            cmd, env=env, stdout=open(out + ".out", "w"),
            stderr=open(out + ".err", "w"), stdin=subprocess.DEVNULL,
            preexec_fn=lambda: __import__("resource").setrlimit(
                __import__("resource").RLIMIT_CORE, (0, 0)))
        pr = Proc(i, inc, p, out, time.monotonic())
        self.procs[i] = pr
        self.all.append(pr)
        self.ev(f"start n{i}.{inc} pid {p.pid} timeout {left}")
        return pr

    def kill(self, i):
        p = self.procs[i]
        if p.stopped:
            p.popen.send_signal(signal.SIGCONT)
        p.killed = True
        p.popen.kill()
        p.popen.wait()
        self.ev(f"kill n{i}.{p.inc}")

    def stop(self, i):
        p = self.procs[i]
        p.popen.send_signal(signal.SIGSTOP)
        p.stopped = True
        self.ev(f"sigstop n{i}.{p.inc}")

    def cont(self, i):
        p = self.procs[i]
        p.popen.send_signal(signal.SIGCONT)
        p.stopped = False
        self.ev(f"sigcont n{i}.{p.inc}")

def run_faults(cl, proxy, c, rng, fault_end):
    nrep, n = c["replicas"], cl.n
    faulty = c["faulty"]
    f = c["f"]
    mix = c["mix"]
    kinds = {
        "crash": ["crash"] * 3 + ["crashlead"] * 3 + ["delay", "reset"],
        "pause": ["pause"] * 3 + ["pauselead", "pauseclient", "delay"],
        "net": ["isolate", "isolate", "split", "delay", "delay", "jitter",
                "reset", "reset", "slowlink", "framedrop", "reorder"],
        "drops": ["framedrop"] * 3 + ["reorder"] * 2 + ["droplead",
                                                          "jitter", "delay"],
        "mixed": ["crash", "pause", "pauselead", "isolate", "split", "delay",
                  "jitter", "reset", "slowlink", "pauseclient", "framedrop",
                  "reorder", "droplead"],
    }[mix]
    active = []
    crashed = {}
    recovering = {}

    def impaired():
        now = time.monotonic()
        s = {a[2] for a in active if a[2] is not None}
        s |= set(crashed)
        s |= {x for x, t in recovering.items() if t > now}
        return s

    def can_impair(x):
        s = impaired()
        return x in s or len(s) < f

    def link_all(i, **kw):
        for j in range(n):
            if j != i:
                proxy.set(i, j, **kw)
                proxy.set(j, i, **kw)

    while time.monotonic() < fault_end:
        now = time.monotonic()
        for a in [a for a in active if a[0] <= now]:
            active.remove(a)
            a[1]()
        for x, t in list(crashed.items()):
            if t <= now:
                cl.ev(f"restart n{x}")
                cl.start(x, cl.procs[x].inc + 1)
                del crashed[x]
                recovering[x] = now + rng.uniform(4.0, 10.0)
        k = rng.choice(kinds)
        d = rng.uniform(0.5, 6.0)
        lead = cl.leader()
        imp = impaired()
        if k in ("crash", "crashlead"):
            cands = [x for x in faulty if x not in crashed
                     and x not in recovering]
            if k == "crashlead":
                cands = [x for x in cands if x == lead]
            cands = [x for x in cands if x not in imp and len(imp) < f]
            if cands:
                x = rng.choice(cands)
                cl.ev(f"fault crash n{x}{' (leader)' if x == lead else ''}"
                      f" for {d:.1f}s")
                cl.kill(x)
                crashed[x] = now + d
        elif k in ("pause", "pauselead"):
            x = lead if k == "pauselead" else rng.randrange(nrep)
            if x in imp or x in crashed or cl.procs[x].stopped \
                    or not can_impair(x):
                pass
            else:
                cl.ev(f"fault pause n{x}"
                      f"{' (leader)' if k == 'pauselead' else ''}"
                      f" for {d:.1f}s")
                cl.stop(x)
                active.append((now + d, lambda x=x: cl.cont(x), x))
        elif k == "pauseclient":
            x = rng.randrange(nrep, n)
            if not cl.procs[x].stopped:
                cl.ev(f"fault pause client n{x} for {d:.1f}s")
                cl.stop(x)
                active.append((now + d, lambda x=x: cl.cont(x), None))
        elif k == "isolate":
            x = lead if rng.random() < 0.4 else rng.randrange(nrep)
            if x not in imp and x not in crashed and can_impair(x):
                cl.ev(f"fault isolate n{x} for {d:.1f}s")
                link_all(x, blocked=True)
                active.append((now + d,
                               lambda x=x: link_all(x, blocked=False), x))
        elif k == "split" and not imp:
            reps = list(range(nrep))
            rng.shuffle(reps)
            a, b = reps[:nrep // 2], reps[nrep // 2:]
            d = rng.uniform(0.5, 3.0)
            cl.ev(f"fault split {a}|{b} for {d:.1f}s")
            pairs = [(x, y) for x in a for y in b] + [(y, x) for x in a
                                                     for y in b]
            for (x, y) in pairs:
                proxy.set(x, y, blocked=True)

            def undo(pairs=pairs):
                for (x, y) in pairs:
                    proxy.set(x, y, blocked=False)
            active.append((now + d, undo, a[0]))
            active.append((now + d, lambda: None, b[0]))
        elif k in ("delay", "slowlink"):
            if k == "delay":
                x = rng.randrange(n)
                dl = rng.uniform(0.01, 0.4)
                cl.ev(f"fault delay n{x}'s links {dl*1000:.0f}ms for {d:.1f}s")
                for j in range(n):
                    if j != x:
                        proxy.set(x, j, delay=dl)
                        proxy.set(j, x, delay=dl)

                def undo(x=x):
                    for j in range(n):
                        if j != x:
                            proxy.set(x, j, delay=0.0)
                            proxy.set(j, x, delay=0.0)
            else:
                x, y = rng.sample(range(n), 2)
                dl = rng.uniform(0.2, 1.5)
                cl.ev(f"fault slow link n{x}->n{y} {dl*1000:.0f}ms "
                      f"for {d:.1f}s")
                proxy.set(x, y, delay=dl)

                def undo(x=x, y=y):
                    proxy.set(x, y, delay=0.0)
            active.append((now + d, undo, None))
        elif k in ("framedrop", "droplead"):
            p = rng.choice([0.01, 0.05, 0.2, 0.5])
            if k == "droplead":
                x = lead
                links = [(x, j) for j in range(n) if j != x] + \
                    [(j, x) for j in range(n) if j != x]
                what = f"n{x}'s links (leader)"
            elif rng.random() < 0.5:
                x = rng.randrange(n)
                out = rng.random() < 0.5
                links = [((x, j) if out else (j, x)) for j in range(n)
                         if j != x]
                what = f"n{x}'s {'outgoing' if out else 'incoming'} links"
            else:
                links = rng.sample(list(proxy.links),
                                   rng.randint(1, len(proxy.links) // 2))
                what = f"{len(links)} links"
            cl.ev(f"fault framedrop {what} {p*100:.0f}% for {d:.1f}s")
            for (x, y) in links:
                proxy.set(x, y, drop=p)

            def undo(links=links):
                for (x, y) in links:
                    proxy.set(x, y, drop=0.0)
            active.append((now + d, undo, None))
        elif k == "reorder":
            p = rng.choice([0.05, 0.2, 0.5])
            cl.ev(f"fault reorder all links {p*100:.0f}% for {d:.1f}s")
            for (x, y) in proxy.links:
                proxy.set(x, y, reorder=p)

            def undo():
                for (x, y) in proxy.links:
                    proxy.set(x, y, reorder=0.0)
            active.append((now + d, undo, None))
        elif k == "jitter":
            jt = rng.uniform(0.01, 0.3)
            cl.ev(f"fault jitter all links {jt*1000:.0f}ms for {d:.1f}s")
            for (x, y) in proxy.links:
                proxy.set(x, y, jitter=jt)

            def undo():
                for (x, y) in proxy.links:
                    proxy.set(x, y, jitter=0.0)
            active.append((now + d, undo, None))
        elif k == "reset":
            x = rng.randrange(n)
            ys = [j for j in range(n) if j != x]
            ys = rng.sample(ys, rng.randint(1, len(ys)))
            cl.ev(f"fault reset n{x}<->{ys}")
            for y in ys:
                proxy.reset(x, y)
                proxy.reset(y, x)
        time.sleep(rng.uniform(0.2, 2.0))
    for a in active:
        a[1]()
    for x in list(crashed):
        cl.ev(f"restart n{x}")
        cl.start(x, cl.procs[x].inc + 1)
    for (x, y) in proxy.links:
        proxy.set(x, y, delay=0.0, jitter=0.0, blocked=False, drop=0.0,
                  reorder=0.0)
    for p in cl.procs.values():
        if p.stopped:
            cl.cont(p.i)
    cl.ev("healed")

EVENT = re.compile(r"^event (\S+) @ .*: node(\d+) from=(\S+) to=(\S+)")

class NodeOut:
    def __init__(self):
        self.rank = None
        self.inv = {}
        self.res = {}
        self.dup = []
        self.heights = []
        self.epoch = 0
        self.epochs = []
        self.log = {}
        self.gaps = []
        self.bal = {}

def parse_node_out(path):
    o = NodeOut()
    pending_h = None
    for ln in open(path, errors="replace"):
        if ln.startswith("E2E "):
            f = ln.split()
            try:
                if f[1] == "X":
                    e = bytes.fromhex(f[2])
                    o.log[int.from_bytes(e[:8], "big")] = e
                elif f[1] == "INV":
                    o.inv[int(f[2])] = (bytes.fromhex(f[3]), int(f[4]))
                elif f[1] == "RES":
                    cnt = int(f[2])
                    if cnt in o.res:
                        o.dup.append(cnt)
                    o.res[cnt] = (bytes.fromhex(f[3]), int(f[4]))
                elif f[1] == "GAP":
                    o.gaps.append((int(f[2]), int(f[3])))
                elif f[1] == "BAL":
                    o.bal[f[2]] = int(f[3])
            except (IndexError, ValueError):
                pass
        elif ln.startswith("event "):
            m = EVENT.match(ln)
            if not m:
                continue
            name, to = m.group(1), m.group(4)
            if name == "epoch":
                o.epoch = max(o.epoch, int(to))
                o.epochs.append((wall_s(ln), int(to)))
            elif name == "exec":
                if pending_h is not None:
                    o.heights.append(tuple(pending_h))
                pending_h = [int(to), None]
            elif name == "mdigest":
                if pending_h is not None:
                    pending_h[1] = int(to)
                    o.heights.append(tuple(pending_h))
                    pending_h = None
                else:
                    o.heights.append((None, int(to)))
            else:
                if pending_h is not None:
                    o.heights.append(tuple(pending_h))
                    pending_h = None
        else:
            m = re.match(r"^node\d+: id (\d+) in the directory", ln)
            if m:
                o.rank = int(m.group(1))
    if pending_h is not None:
        o.heights.append(tuple(pending_h))
    return o

WALL = re.compile(r"@ (\d+-\d+-\d+)T(\d+):(\d+):(\d+)\.(\d+)")

def wall_s(ln):
    m = WALL.search(ln)
    if not m:
        return None
    import calendar
    y, mo, d = (int(x) for x in m.group(1).split("-"))
    t = calendar.timegm((y, mo, d, int(m.group(2)), int(m.group(3)),
                         int(m.group(4)), 0, 0, 0))
    return t + int(m.group(5)[:6].ljust(6, "0")) / 1e6

def decode_entry(e):
    i = int.from_bytes(e[0:8], "big")
    kl = int.from_bytes(e[8:10], "big")
    key = e[10:10 + kl]
    p = 10 + kl
    cnt = int.from_bytes(e[p:p + 8], "big")
    ol = int.from_bytes(e[p + 8:p + 12], "big")
    op = e[p + 12:p + 12 + ol]
    res = e[p + 12 + ol:]
    return i, key, cnt, op, res

def be(x, n=8):
    return (x % (1 << (8 * n))).to_bytes(n, "big")

class KVModel:
    def __init__(self, ranks):
        self.ranks = ranks
        self.store = {}

    def step(self, src, cnt, op):
        if len(op) == 9 and op[0] == 0:
            k = int.from_bytes(op[1:9], "big")
            if k in self.store:
                c, v = self.store[k]
                return b"\x01" + be(c) + be(len(v)) + v
            return b"\x00" + be(0) + be(0)
        if len(op) >= 1 and op[0] == 1:
            val = op[1:]
            r = self.ranks.get(src)
            if r is None:
                return b"\x02" + be(0)
            cnt %= U64
            cur = self.store.get(r)
            if cur is not None and cnt <= cur[0]:
                return b"\x02" + be(cur[0])
            self.store[r] = (cnt, val)
            return b"\x03" + be(cnt)
        return None

class PayModel:
    def __init__(self, bal):
        self.bal = dict(bal)

    def step(self, src, cnt, op):
        if op == b"\x00":
            return b"\x00" + be(self.bal.get(src, 0))
        if len(op) >= 9 and op[0] == 1:
            amt = int.from_bytes(op[1:9], "big")
            dest = op[9:]
            sb = self.bal.get(src, 0)
            if amt > sb:
                return b"\x01\x00"
            self.bal[src] = sb - amt
            self.bal[dest] = (self.bal.get(dest, 0) + amt) % U64
            return b"\x01\x01"
        return None

def show_op(app, op):
    if app == "kv":
        if len(op) == 9 and op[0] == 0:
            return f"R{int.from_bytes(op[1:9], 'big')}"
        return f"W{op[1:].hex()[:16]}"
    if op == b"\x00":
        return "Read"
    return (f"Pay{int.from_bytes(op[1:9], 'big')}->{op[9:].hex()[:8]}"
            if len(op) >= 9 else op.hex())

def check_replicas(cl, outs, fails, notes):
    at = {}
    maxep = 0
    for p in cl.all:
        if p.i >= cl.c["replicas"]:
            continue
        o = outs[(p.i, p.inc)]
        maxep = max(maxep, o.epoch)
        if p.i in cl.c["byz_ids"]:
            continue
        cur = None
        last_h = -1
        for (h, d) in o.heights:
            if d is not None:
                cur = d
            if h is None:
                continue
            if h < last_h:
                notes.append(f"n{p.i}.{p.inc}: height went down {last_h} -> {h}")
            last_h = h
            at.setdefault(h, {})[f"n{p.i}.{p.inc}"] = cur
    bad = 0
    for h in sorted(at):
        ds = set(at[h].values())
        if len(ds) > 1:
            bad += 1
            if bad <= 5:
                fails.append(f"replicas disagree at height {h}: {at[h]}")
    heights = [h for h in at if len(at[h]) >= 2]
    return maxep, (max(heights) if heights else 0), len(at)

def check_log(cl, outs, keyhex, fails, notes):
    c = cl.c
    nrep = c["replicas"]
    byz = c["byz_ids"]
    log_at = {}
    for p in cl.all:
        if p.i >= nrep or p.i in byz:
            continue
        for i, e in outs[(p.i, p.inc)].log.items():
            log_at.setdefault(i, {})[f"n{p.i}.{p.inc}"] = e
    nbad = 0
    entries = {}
    for i in sorted(log_at):
        es = set(log_at[i].values())
        if len(es) > 1:
            nbad += 1
            if nbad <= 5:
                def sh(e):
                    _, src, cnt, op, res = decode_entry(e)
                    return (f"{src.hex()[:8]}#{cnt} {show_op(c['app'], op)}"
                            f" -> {res.hex()}")
                fails.append(f"log: replicas disagree on entry {i}: " +
                             ", ".join(f"{w}={sh(e)}"
                                       for w, e in log_at[i].items()))
        entries[i] = next(iter(es))
    if not entries:
        fails.append("log: no replica printed an executed operation")
        return 0, 0
    keys = [bytes.fromhex(h) for h in keyhex]
    ranks = {k: r for r, k in enumerate(sorted(keys))}
    if c["app"] == "kv":
        model = KVModel(ranks)
    else:
        bal = {}
        for p in cl.all:
            b = outs[(p.i, p.inc)].bal
            if b:
                bal = {bytes.fromhex(k): v for k, v in b.items()}
                break
        if not bal:
            fails.append("log: no node printed the initial balances")
        model = PayModel(bal)
    top = max(entries)
    replayed = 0
    nres = 0
    for i in range(1, top + 1):
        e = entries.get(i)
        if e is None:
            liars = [f"n{p.i}.{p.inc}" for p in cl.all
                     if p.i < nrep and p.i not in byz
                     and any(j > i for j in outs[(p.i, p.inc)].log)
                     and not any(a <= i <= b
                                 for (a, b) in outs[(p.i, p.inc)].gaps)]
            if liars:
                fails.append(f"log: entry {i} printed by no honest replica, "
                             f"though {', '.join(liars)} printed entries past "
                             "it and no gap over it")
            else:
                notes.append(f"log: entry {i} printed by no honest replica "
                             f"(of {top}; gaps); the model stops there")
            break
        _, src, cnt, op, res = decode_entry(e)
        want = model.step(src, cnt, op)
        if want != res:
            nres += 1
            if nres <= 5:
                fails.append(f"log: entry {i} ({src.hex()[:8]} #{cnt} "
                             f"{show_op(c['app'], op)}): result {res.hex()}, "
                             f"the model's {want.hex() if want else want}")
        replayed = i
    complete = replayed == top
    pos = {}
    for i, e in entries.items():
        _, src, cnt, op, _ = decode_entry(e)
        if (src, cnt) in pos:
            fails.append(f"log: {src.hex()[:8]} #{cnt} executed twice "
                         f"(entries {pos[(src, cnt)]} and {i})")
        pos[(src, cnt)] = i
    honest = [i for i in range(nrep, cl.n) if i not in byz]
    ops = []
    for x in honest:
        key = keys[x]
        o = outs[("client", x)]
        for i, (op, t) in o.inv.items():
            idx = pos.get((key, i))
            got = o.res.get(i)
            if idx is not None:
                _, _, _, lop, lres = decode_entry(entries[idx])
                if lop != op:
                    fails.append(f"log: n{x}'s operation {i} offered as "
                                 f"{show_op(c['app'], op)}, executed as "
                                 f"{show_op(c['app'], lop)} (entry {idx})")
                if got is not None and got[0] != lres:
                    fails.append(f"log: n{x}'s operation {i}: accepted "
                                 f"{got[0].hex()}, executed {lres.hex()} "
                                 f"(entry {idx})")
            elif got is not None:
                (fails if complete else notes).append(
                    f"log: n{x}'s operation {i} answered but in no entry"
                    f"{'' if complete else ' printed'}")
            ops.append((t, got[1] if got else None, idx,
                        f"n{x}#{i}"))
        for (src, cnt), idx in pos.items():
            if src == key and cnt not in o.inv:
                fails.append(f"log: entry {idx} is n{x}'s operation {cnt}, "
                             "which it never offered")
    done = sorted((r, idx, d) for (_, r, idx, d) in ops
                  if r is not None and idx is not None)
    times = [x[0] for x in done]
    pref, best = [], (-1, "")
    for (_, idx, d) in done:
        if idx > best[0]:
            best = (idx, d)
        pref.append(best)
    nrt = 0
    for (t, _, idx, d) in ops:
        if idx is None:
            continue
        k = bisect.bisect_left(times, t)
        if k and pref[k - 1][0] > idx:
            nrt += 1
            if nrt <= 3:
                fails.append(f"log: not linearizable: {d} (entry {idx}) "
                             f"offered after {pref[k - 1][1]} (entry "
                             f"{pref[k - 1][0]}) was answered")
    return len(entries), replayed

def check_kv_clients(cl, outs, keyhex, fails, notes):
    c = cl.c
    nrep = c["replicas"]
    byz = c["byz_ids"]
    honest = [x for x in range(nrep, cl.n) if x not in byz]
    entry_rank = {x: outs[("client", x)].rank for x in range(nrep, cl.n)}
    byz_ranks = {entry_rank[x] for x in byz if x >= nrep}
    rank_entry = {r: e for e, r in entry_rank.items() if r is not None}
    INF = float("inf")
    perkey = {}
    for e in honest:
        o = outs[("client", e)]
        r = entry_rank[e]
        for i, (op, t) in o.inv.items():
            got = o.res.get(i)
            if op[0] == 1:
                if got is None:
                    perkey.setdefault(r, []).append(
                        [t, INF, None, False, f"n{e} W{i} pending", e, i])
                    continue
                res, tr = got
                if len(res) != 9 or res[0] not in (2, 3):
                    fails.append(f"client n{e}: write {i}: result "
                                 f"{res.hex()}")
                    continue
                ok, ver = res[0] == 3, int.from_bytes(res[1:9], "big")
                if ok and ver != i:
                    fails.append(f"client n{e}: write {i} installed at "
                                 f"version {ver}")
                if not ok and ver <= i:
                    fails.append(f"client n{e}: write {i} refused with "
                                 f"version {ver}, not newer")
                perkey.setdefault(r, []).append(
                    [t, tr, ver, ok, f"n{e} W{i}={'ok' if ok else 'no'}@{ver}",
                     e, i])
            else:
                key = int.from_bytes(op[1:9], "big")
                if got is None or key in byz_ranks:
                    continue
                res, tr = got
                if len(res) < 17 or res[0] > 1:
                    fails.append(f"client n{e}: read {i}: result {res.hex()}")
                    continue
                ok = res[0] == 1
                ver = int.from_bytes(res[1:9], "big")
                val = res[17:]
                if not ok:
                    if ver != 0 or val:
                        fails.append(f"client n{e}: read {i} of key {key}: "
                                     f"absent, but entry {ver} {val.hex()}")
                    v = -1
                else:
                    v = ver
                    if len(val) != 16 or val[:4] != b"E2E1":
                        fails.append(f"client n{e}: read {i} of key {key}: "
                                     f"value {val.hex()} not a write's")
                    else:
                        we = int.from_bytes(val[4:8], "big")
                        wc = int.from_bytes(val[8:16], "big")
                        if wc != ver or entry_rank.get(we) != key:
                            fails.append(
                                f"client n{e}: read {i} of key {key}: entry "
                                f"{ver} holds write {wc} of n{we} (rank "
                                f"{entry_rank.get(we)})")
                perkey.setdefault(key, []).append(
                    [t, tr, v, False, f"n{e} R{i}@{v}", e, i])
    for key, ops in perkey.items():
        we = rank_entry.get(key)
        writes = {o[6]: o for o in ops if o[5] == we and " W" in o[4]}
        seen = {o[2] for o in ops if o[2] is not None and o[2] >= 0}
        for v in sorted(seen):
            w = writes.get(v)
            if w is None:
                fails.append(f"key {key}: version {v} seen, but its writer "
                             f"(n{we}) never offered write {v}")
            elif w[2] is None:
                w[2], w[3] = v, True
            elif not w[3] and w[2] != v:
                fails.append(f"key {key}: version {v} seen, but write {v} "
                             f"was refused ({w[4]})")
        ops[:] = [o for o in ops if o[2] is not None]
        ends = sorted((o[1], o[2], o[4]) for o in ops if o[1] != INF)
        times = [x[0] for x in ends]
        pref, best = [], (-2, "")
        for (_, v, d) in ends:
            if v > best[0]:
                best = (v, d)
            pref.append(best)
        nbad = 0
        for o in ops:
            k = bisect.bisect_left(times, o[0])
            if k == 0:
                continue
            mv, md = pref[k - 1]
            if mv > o[2] or (o[3] and mv == o[2]):
                nbad += 1
                if nbad <= 3:
                    fails.append(f"key {key}: not linearizable: {o[4]} began "
                                 f"after {md} ended")

def check_clients(cl, outs, heal_ns, end_ns, live, fails, notes):
    c = cl.c
    nrep = c["replicas"]
    nops = nres = 0
    for e in range(nrep, cl.n):
        o = outs[("client", e)]
        if e in c["byz_ids"]:
            continue
        nops += len(o.inv)
        nres += len(o.res)
        for cnt in o.dup:
            fails.append(f"client n{e}: two results for operation {cnt}")
        for cnt in o.res:
            if cnt not in o.inv:
                fails.append(f"client n{e}: a result for operation {cnt}, "
                             "never offered")
        firsts = [t for (_, t) in o.res.values() if t >= heal_ns]
        if not firsts:
            if live["bound"] <= live["window"]:
                fails.append(f"liveness: client n{e}: no answer after the "
                             f"heal (bound {live['bound']:.0f}s)")
            elif live["advanced"]:
                notes.append(f"liveness: client n{e}: no answer in the live "
                             f"phase, whose {live['window']:.0f}s are less "
                             f"than the bound {live['bound']:.0f}s; the honest"
                             " replicas' epochs advanced after the heal")
            else:
                fails.append(f"liveness: client n{e}: no answer after the "
                             "heal, and no honest replica changed epoch after"
                             " it")
            continue
        first = min(firsts)
        if (first - heal_ns) / 1e9 > live["bound"]:
            fails.append(f"liveness: client n{e}: first answer "
                         f"{(first - heal_ns) / 1e9:.1f}s after the heal "
                         f"(bound {live['bound']:.0f}s)")
        after = sorted(i for i, x in o.inv.items() if x[1] >= heal_ns)
        late = [i for i in after if i not in o.res
                and o.inv[i][1] < end_ns - (live["bound"] + 5) * 1e9]
        if late:
            fails.append(f"liveness: client n{e}: {len(late)} operations "
                         f"offered after the heal never answered (first "
                         f"{late[0]})")
    return nops, nres

BADERR = re.compile(r"panic|PANIC|error|Error|Segmentation|abort|INTERNAL|"
                    r"uncaught|stack overflow|Assertion")

def check_procs(cl, fails, notes):
    for p in cl.all:
        rc = p.rc
        err = open(p.out + ".err", errors="replace").read()
        if p.killed:
            continue
        who = f"n{p.i}.{p.inc}{' (Byzantine)' if p.i in cl.c['byz_ids'] else ''}"
        if rc != 0:
            fails.append(f"{who} exited {rc}: {err.strip()[:300]}")
        elif err.strip():
            if BADERR.search(err):
                fails.append(f"{who} stderr: {err.strip()[:300]}")
            else:
                notes.append(f"{who} stderr: {err.strip()[:200]}")

class Inc:
    def __init__(self, rundir, d):
        self.i, self.inc, self.rc, self.killed = (d["i"], d["inc"], d["rc"],
                                                  d["killed"])
        self.out = os.path.join(rundir, f"n{self.i}.{self.inc}")

def live_bound(c, cl, outs, run, maxep):
    heal_wall = run.get("heal_wall")
    eps = [x for p in cl.all if p.i < c["replicas"]
           and p.i not in c["byz_ids"] for x in outs[(p.i, p.inc)].epochs
           if x[0] is not None]
    if heal_wall is None:
        e, advanced = maxep, True
    else:
        e = max([ep for (t, ep) in eps if t <= heal_wall], default=0)
        advanced = any(t > heal_wall + 0.5 for (t, _) in eps)
    vd = c["vduration0"] / 1000
    bound = run["live_bound"] + vd * sum(2 ** (e + k)
                                         for k in range(c["f"] + 1))
    return {"bound": bound, "window": c["live"] - 8, "epoch": e,
            "advanced": advanced}

def check_run(rundir):
    c = json.load(open(os.path.join(rundir, "config.json")))
    c["byz_ids"] = set(c["byz_ids"])
    run = json.load(open(os.path.join(rundir, "run.json")))
    keyhex = json.load(open(os.path.join(rundir, "keys", "pub.json")))
    cl = argparse.Namespace(c=c, n=c["replicas"] + c["clients"],
                            all=[Inc(rundir, d) for d in run["procs"]])
    outs = {}
    for p in cl.all:
        outs[(p.i, p.inc)] = parse_node_out(p.out + ".out")
    for x in range(c["replicas"], cl.n):
        o = NodeOut()
        for p in cl.all:
            if p.i == x:
                q = outs[(p.i, p.inc)]
                o.rank = q.rank if q.rank is not None else o.rank
                o.inv.update(q.inv)
                o.res.update(q.res)
                o.dup += q.dup
                o.bal = o.bal or q.bal
        outs[("client", x)] = o
    fails, notes = list(run["fails"]), []
    check_procs(cl, fails, notes)
    maxep, maxh, _ = check_replicas(cl, outs, fails, notes)
    nlog, replayed = check_log(cl, outs, keyhex, fails, notes)
    if c["app"] == "kv":
        check_kv_clients(cl, outs, keyhex, fails, notes)
    heal_ns = run["heal_ns"]
    live = live_bound(c, cl, outs, run, maxep)
    if live["bound"] > live["window"]:
        notes.append(f"liveness bound {live['bound']:.0f}s (epoch "
                     f"{live['epoch']} at the heal, f={c['f']}) exceeds the "
                     f"live phase's {live['window']:.0f}s")
    client_end = heal_ns + (c["live"] - 6) * 1e9
    nops, nres = check_clients(cl, outs, heal_ns, client_end, live, fails,
                               notes)
    return fails, notes, (nops, nres, maxh, maxep, nlog, replayed)

def ensure_shim(outdir):
    so = os.path.join(outdir, "redirect.so")
    if (not os.path.exists(so)
            or os.path.getmtime(so) < os.path.getmtime(SHIM_SRC)):
        subprocess.check_call(["gcc", "-O2", "-shared", "-fPIC", "-o", so,
                               SHIM_SRC, "-ldl"])
    return so

def describe(c):
    reps = []
    for x in c["faulty"]:
        r = c["by_rank"].index(x)
        plan = c["byz_replicas"].get(str(r))
        reps.append(f"n{x}" + (f":{plan[0]}" if plan else ":crash"))
    s = f"faulty=[{','.join(reps)}]"
    if c["byz_client"]:
        s += f" byzclient=n{c['byz_client_id']}:{c['byz_client'][0]}"
    if c["byz_ids"] and c["persist"]:
        s += " persist"
    return s

def one_run(seed, args, outdir, shim):
    c = config_of(seed, args)
    rundir = os.path.join(outdir, f"run-{seed}")
    shutil.rmtree(rundir, ignore_errors=True)
    os.makedirs(rundir)
    n = c["replicas"] + c["clients"]
    subprocess.check_call([KEYGEN, "--num", str(n), "--outdir",
                           os.path.join(rundir, "keys")],
                          stdout=subprocess.DEVNULL)
    base = 25000 + (seed % 48) * 160
    rng = random.Random(c["fault_seed"])
    pub = json.load(open(os.path.join(rundir, "keys", "pub.json")))
    c["by_rank"] = sorted(range(c["replicas"]), key=lambda i: pub[i])
    c["faulty"] = [c["by_rank"][r] for r in c["faulty_ranks"]]
    c["byz_env"] = {}
    for r, (_, env) in c["byz_replicas"].items():
        c["byz_env"][str(c["by_rank"][int(r)])] = env
    c["byz_client_id"] = n - 1 if c["byz_client"] else None
    if c["byz_client"]:
        c["byz_env"][str(n - 1)] = c["byz_client"][1]
    c["byz_ids"] = sorted(int(x) for x in c["byz_env"])
    with open(os.path.join(rundir, "config.json"), "w") as f:
        json.dump(c, f, indent=1)
    c["byz_ids"] = set(c["byz_ids"])
    cl = Cluster(c, rundir, shim, base)
    total = c["warm"] + c["fault"] + c["live"]
    cl.end = time.monotonic() + total + 4
    cl.byz_end = time.monotonic() + c["warm"] + c["fault"] + 2
    proxy = Proxy(n, base, cl.pport, random.Random(c["fault_seed"] + 1))
    fails, notes = [], []
    try:
        for i in range(n):
            cl.start(i, 0)
        time.sleep(c["warm"] + 2)
        cl.ev("faults begin")
        run_faults(cl, proxy, c, rng, time.monotonic() + c["fault"])
        heal_ns = time.monotonic_ns()
        heal_wall = time.time()
        hard = cl.end + 45
        for p in list(cl.procs.values()):
            left = hard - time.monotonic()
            try:
                p.popen.wait(max(1, left))
            except subprocess.TimeoutExpired:
                fails.append(f"n{p.i}.{p.inc} still running 45s past its "
                             "timeout (SIGABRTed)")
                p.popen.send_signal(signal.SIGABRT)
                try:
                    p.popen.wait(10)
                except subprocess.TimeoutExpired:
                    p.popen.kill()
                    p.popen.wait()
        end_ns = time.monotonic_ns()
    finally:
        for p in cl.all:
            if p.popen.poll() is None:
                p.popen.kill()
                p.popen.wait()
        proxy.close()
    cl.ev(f"done; proxy dropped {proxy.frames_dropped} frames, reordered "
          f"{proxy.frames_reordered}")
    run = {"heal_ns": heal_ns, "heal_wall": heal_wall, "end_ns": end_ns,
           "live_bound": args.live_bound, "fails": fails,
           "frames_dropped": proxy.frames_dropped,
           "frames_reordered": proxy.frames_reordered,
           "procs": [{"i": p.i, "inc": p.inc, "rc": p.popen.returncode,
                      "killed": p.killed} for p in cl.all]}
    with open(os.path.join(rundir, "run.json"), "w") as f:
        json.dump(run, f, indent=1)
    fails, notes, (nops, nres, maxh, maxep, nlog, replayed) = \
        check_run(rundir)
    summary = (f"seed={seed} app={c['app']} n={c['replicas']}+"
               f"{c['clients']} mix={c['mix']} {describe(c)} "
               f"ops={nops} answered={nres} log={nlog} replayed={replayed} "
               f"exec={maxh} epoch={maxep} incarnations={len(run['procs'])} "
               f"framedrops={proxy.frames_dropped} "
               f"proxied={proxy.bytes // 1024}KiB")
    return c, rundir, fails, notes, summary

def replay_args(args):
    out = ""
    for k in ("mix", "byz", "byz_client", "replicas", "app"):
        v = getattr(args, k)
        if v != "any":
            out += f" --{k.replace('_', '-')} {v}"
    if args.clients is not None:
        out += f" --clients {args.clients}"
    if args.persist:
        out += " --persist"
    if args.no_persist:
        out += " --no-persist"
    if (args.min_fault, args.max_fault) != (20, 50):
        out += f" --min-fault {args.min_fault} --max-fault {args.max_fault}"
    if args.live != 45:
        out += f" --live {args.live}"
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--time", type=float, default=0,
                    help="run seeds until this many seconds have passed")
    ap.add_argument("--runs", type=int, default=0)
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--replay", type=int, default=None)
    ap.add_argument("--mix", default="any", choices=MIXES + ["any"])
    ap.add_argument("--replicas", default="any",
                    help="4, 7, ... or any (4 in 2 runs of 3, else 7)")
    ap.add_argument("--app", default="any", choices=["kv", "pay", "any"])
    ap.add_argument("--clients", type=int, default=None,
                    help="honest clients (2 or 3 from the seed)")
    ap.add_argument("--byz", default="any", choices=["none", "on", "any"],
                    help="the faulty replicas Byzantine: never, at least "
                    "one, or as the seed draws (each 3 runs in 5)")
    ap.add_argument("--byz-client", default="any",
                    choices=["none", "on", "any"],
                    help="a Byzantine client besides the honest ones: never, "
                    "always, or as the seed draws (2 runs in 5)")
    ap.add_argument("--persist", action="store_true",
                    help="Byzantine nodes stay Byzantine after the heal")
    ap.add_argument("--no-persist", action="store_true",
                    help="Byzantine nodes turn honest at the heal")
    ap.add_argument("--min-fault", type=int, default=20)
    ap.add_argument("--max-fault", type=int, default=50)
    ap.add_argument("--live", type=int, default=45,
                    help="seconds after the heal")
    ap.add_argument("--live-bound", type=float, default=15,
                    help="seconds the first answer after the heal may take, "
                    "plus 3 request timers at the highest epoch")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--check", default=None, metavar="RUNDIR",
                    help="only check a kept run's files again")
    ap.add_argument("--stop-on-fail", action="store_true")
    ap.add_argument("--out", default=os.environ.get(
        "E2E_OUT", os.path.join(HERE, "out")))
    args = ap.parse_args()
    if args.check:
        fails, notes, stats = check_run(args.check)
        for x in fails:
            log("   fail: " + x)
        for x in notes:
            log("   note: " + x)
        log(f"{'FAIL' if fails else 'PASS'} ops={stats[0]} "
            f"answered={stats[1]} exec={stats[2]} epoch={stats[3]} "
            f"log={stats[4]} replayed={stats[5]}")
        sys.exit(1 if fails else 0)
    for b in (NODE, KEYGEN):
        if not os.path.exists(b):
            sys.exit(f"missing {b}: lake build e2enode (pbft), keygen "
                     "(framework)")
    os.makedirs(args.out, exist_ok=True)
    shim = ensure_shim(args.out)
    if args.replay is not None:
        seeds = iter([args.replay])
        args.keep = True
    else:
        s0 = args.seed if args.seed is not None else random.randrange(1 << 20)
        seeds = iter(range(s0, s0 + 10 ** 9))
    start = time.monotonic()
    runs = npass = 0
    verdicts = open(os.path.join(args.out, "verdicts.txt"), "a")
    for seed in seeds:
        if args.replay is None:
            if args.runs and runs >= args.runs:
                break
            if args.time and time.monotonic() - start > args.time:
                break
            if not args.runs and not args.time and runs >= 1:
                break
        t = time.monotonic()
        c, rundir, fails, notes, summary = one_run(seed, args, args.out, shim)
        runs += 1
        dt = time.monotonic() - t
        verdict = "FAIL" if fails else "PASS"
        line = f"{verdict} {summary} {dt:.0f}s"
        log(line)
        for x in fails:
            log("   fail: " + x)
        for x in notes[:5]:
            log("   note: " + x)
        verdicts.write(line + "\n")
        for x in fails:
            verdicts.write("   fail: " + x + "\n")
        for x in notes[:5]:
            verdicts.write("   note: " + x + "\n")
        verdicts.flush()
        if fails:
            how = replay_args(args)
            log(f"   replay: python3 {sys.argv[0]} --replay {seed}{how}"
                f"  (logs in {rundir})")
            verdicts.write(f"   replay: --replay {seed}{how}\n")
            if args.stop_on_fail:
                break
        else:
            npass += 1
            if not args.keep:
                shutil.rmtree(rundir, ignore_errors=True)
    log(f"{runs} runs, {npass} PASS, {runs - npass} FAIL, "
        f"{time.monotonic() - start:.0f}s")
    sys.exit(0 if npass == runs else 1)

if __name__ == "__main__":
    main()
