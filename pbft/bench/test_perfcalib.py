#!/usr/bin/env python3
import collections
import gzip
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import perfcalib as pc

C_SRC = r"""
__attribute__((noinline)) int hot_a(int x) { return x * 3 + 1; }
__attribute__((noinline)) int hot_b(int x) { return x ^ 7; }
__attribute__((noinline)) int caller(int x) { return hot_a(x) + hot_b(x); }
__attribute__((noinline)) int initialize_mod(int x) { return hot_a(x); }
static __attribute__((noinline)) int local_fn(int x) { return x - 1; }
int main(int c, char **v) { return caller(c) + local_fn(c) + initialize_mod(c); }
"""

SCRIPT = """\
protocol 100 cycles:u:
\t          401000 hot_a
\t          401100 caller
\t          401200 main

protocol 100 cycles:u:
\tffffffff84000b90 [unknown]
\t          401000 hot_a
\t          401100 caller

ingress 101 cycles:u:
\t          401010 hot_b
\t          401100 caller

ingress 101 cycles:u:
\t    7f0000001000 memcpy
\t          401100 caller

ingress 101 cycles:u:
\t          401000 hot_a
\t          401300 initialize_mod
\t          401200 main

pool 102 cycles:u:
\t    7f0000002000 [unknown]

"""

def cc():
    for c in ("cc", "gcc", "clang"):
        if shutil.which(c):
            return c
    try:
        prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True,
                                text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    c = os.path.join(prefix, "bin", "clang")
    return c if shutil.which(c) else None

class PerfCalibTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = pathlib.Path(tempfile.mkdtemp(prefix="perfcalib-test-"))
        compiler = cc()
        if compiler is None:
            raise unittest.SkipTest("no C compiler")
        src = cls.tmp / "t.c"
        src.write_text(C_SRC)
        cls.binary = cls.tmp / "t"
        subprocess.run([compiler, "-O1", "-ffunction-sections", "-o", str(cls.binary),
                        str(src)], check=True)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_fold(self):
        c = pc.fold(SCRIPT.splitlines(True))
        self.assertEqual(sum(c.values()), 6)
        self.assertEqual(c["[thread:protocol];main;caller;hot_a"], 1)
        self.assertEqual(c["[thread:protocol];caller;hot_a;[kernel]"], 1)
        self.assertEqual(c["[thread:pool];[unknown]"], 1)

    def test_folded_roundtrip(self):
        c = pc.fold(SCRIPT.splitlines(True))
        out = self.tmp / "f.txt.gz"
        pc.write_folded(c, out)
        self.assertEqual(pc.read_folded(out), c)

    def test_weigh(self):
        syms = pc.text_symbols(self.binary)
        for s in ("hot_a", "hot_b", "caller", "main", "local_fn"):
            self.assertIn(s, syms)
        self.assertNotIn("memcpy", syms)
        n, selfc, incl, threads = pc.weigh(pc.fold(SCRIPT.splitlines(True)), syms)
        self.assertEqual(n, 5)
        self.assertEqual(selfc["hot_a"], 2)
        self.assertEqual(selfc["hot_b"], 1)
        self.assertEqual(selfc["caller"], 0)
        self.assertEqual(incl["caller"], 4)
        self.assertEqual(threads, collections.Counter(protocol=2, ingress=2, pool=1))

    def test_order_normalized(self):
        x = collections.Counter({"[thread:p];caller;hot_a": 90})
        y = collections.Counter({"[thread:p];caller;hot_b": 10,
                                 "[thread:p];caller;hot_a": 1})
        order, summary = pc.make_order([("x", x), ("y", y)], self.binary)
        self.assertEqual(order[:2], ["hot_a", "hot_b"])
        self.assertEqual(order[2:], ["caller"])
        y2 = collections.Counter({"[thread:p];caller;hot_b": 30})
        x2 = collections.Counter({"[thread:p];caller;hot_a": 900,
                                  "[thread:p];caller;hot_b": 900})
        order, _ = pc.make_order([("x", x2), ("y", y2)], self.binary)
        self.assertEqual(order[0], "hot_b")
        self.assertEqual(summary["symbols_by_self"], 2)
        self.assertEqual(summary["binary_sha256"], pc.sha256(self.binary))

    def test_order_only_binary_symbols(self):
        c = collections.Counter({"[thread:p];main;memcpy": 5, "[thread:p];main;local_fn": 1})
        order, _ = pc.make_order([("h", c)], self.binary)
        self.assertEqual(order, ["local_fn", "main"])

    def test_contiguity(self):
        r = pc.contiguity(self.binary, ["hot_a", "hot_b", "nosuch"])
        self.assertEqual((r["found"], r["of"]), (2, 3))

    def test_cli(self):
        txt = self.tmp / "s.txt"
        txt.write_text(SCRIPT)
        f = self.tmp / "s.folded.gz"
        tool = os.path.join(os.path.dirname(os.path.abspath(__file__)), "perfcalib.py")
        subprocess.run([sys.executable, tool, "fold-text", str(txt), "--out", str(f)],
                       check=True, stdout=subprocess.DEVNULL)
        o, s = self.tmp / "o.txt", self.tmp / "s.json"
        subprocess.run([sys.executable, tool, "order", "--binary", str(self.binary),
                        "--out", str(o), "--summary", str(s), "h0=%s" % f],
                       check=True, stdout=subprocess.DEVNULL)
        self.assertEqual(o.read_text().split(), ["hot_a", "hot_b", "caller", "main"])

    @unittest.skipUnless(os.environ.get("PERFCALIB_DATA"), "PERFCALIB_DATA unset")
    def test_real_recording(self):
        d = pathlib.Path(os.environ["PERFCALIB_DATA"])
        binary = os.environ["PERFCALIB_BINARY"]
        inputs = []
        for data in sorted(d.glob("perf-host*.data.gz")):
            exe = data.with_name(data.name.replace(".data.gz", ".exe"))
            out = self.tmp / (data.name + ".folded.gz")
            n = pc.fold_perf_data(data, binary, out,
                                  exe.read_text().strip() if exe.exists() else None)
            self.assertGreater(n, 1000)
            inputs.append((data.name, pc.read_folded(out)))
        order, summary = pc.make_order(inputs, binary)
        self.assertGreater(len(order), 50)
        for lab, v in summary["inputs"].items():
            self.assertGreater(v["samples_self_in_binary"], 0.5 * v["samples"], lab)

if __name__ == "__main__":
    unittest.main()
