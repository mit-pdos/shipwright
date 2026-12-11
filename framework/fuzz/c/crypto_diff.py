#!/usr/bin/env python3

import argparse
import hashlib
import hmac
import os
import random
import re
import subprocess
import sys
import tempfile
import time

P = int(
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD1"
    "29024E088A67CC74020BBEA63B139B22514A08798E3404DD"
    "EF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245"
    "E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED"
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381"
    "FFFFFFFFFFFFFFFF", 16)
SHA1_PREFIX = bytes.fromhex("3021300906052b0e03021a05000414")

def hx(b):
    return b.hex() if b else "-"

def unhx(s):
    return b"" if s == "-" else bytes.fromhex(s)

class Key:
    def __init__(self, d, bits):
        pem = os.path.join(d, f"k{bits}.pem")
        subprocess.run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt",
                        f"rsa_keygen_bits:{bits}", "-out", pem],
                       check=True, capture_output=True)
        self.priv = subprocess.run(["openssl", "pkey", "-in", pem, "-outform", "DER"],
                                   check=True, capture_output=True).stdout
        self.pub = subprocess.run(["openssl", "pkey", "-in", pem, "-pubout",
                                   "-outform", "DER"],
                                  check=True, capture_output=True).stdout
        text = subprocess.run(["openssl", "pkey", "-in", pem, "-text", "-noout"],
                              check=True, capture_output=True, text=True).stdout
        self.n = self.field(text, "modulus")
        self.d = self.field(text, "privateExponent")
        self.e = int(re.search(r"publicExponent: (\d+)", text).group(1))
        self.k = (self.n.bit_length() + 7) // 8

    @staticmethod
    def field(text, name):
        m = re.search(name + r":\s*\n((?:\s+[0-9a-f:]+\n)+)", text)
        return int(re.sub(r"[\s:]", "", m.group(1)), 16)

    def em(self, msg):
        t = SHA1_PREFIX + hashlib.sha1(msg).digest()
        return b"\x00\x01" + b"\xff" * (self.k - len(t) - 3) + b"\x00" + t

    def sign(self, msg):
        return pow(int.from_bytes(self.em(msg), "big"), self.d, self.n).to_bytes(self.k, "big")

    def verify(self, msg, sig):
        if len(sig) != self.k:
            return False
        s = int.from_bytes(sig, "big")
        if s >= self.n:
            return False
        return pow(s, self.e, self.n).to_bytes(self.k, "big") == self.em(msg)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--time", type=int, default=60)
    ap.add_argument("--seed", type=int, default=None)
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--bin", default=os.path.join(here, "bin", "crypto_diff"))
    a = ap.parse_args()
    seed = a.seed if a.seed is not None else int(time.time())
    r = random.Random(seed)
    tmp = tempfile.mkdtemp(prefix="crypto_diff.")
    keys = [Key(tmp, b) for b in (1024, 1024, 512, 2048)]
    for f in os.listdir(tmp):
        os.unlink(os.path.join(tmp, f))
    os.rmdir(tmp)
    p = subprocess.Popen([a.bin], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         text=True, bufsize=1)

    def call(line):
        p.stdin.write(line + "\n")
        p.stdin.flush()
        out = p.stdout.readline()
        if not out:
            print(f"FAIL seed={seed}: crypto_diff died on: {line[:200]}")
            sys.exit(1)
        return out.strip()

    def rbytes(maxlen):
        n = r.choice([0, 1, r.randrange(64), 64, 65, r.randrange(maxlen + 1)])
        return r.randbytes(n)

    def check(ok, what):
        if not ok:
            print(f"FAIL seed={seed}: {what}")
            sys.exit(1)

    t_end = time.time() + a.time
    n = 0
    while time.time() < t_end:
        n += 1
        op = r.randrange(7)
        if op == 0:
            m = rbytes(5000)
            check(unhx(call(f"md5 {hx(m)}")) == hashlib.md5(m).digest(),
                  f"md5 of {len(m)} bytes")
        elif op == 1:
            alg = r.choice([0, 1, 1, 0, 2, 255])
            k, m = rbytes(200), rbytes(3000)
            got = unhx(call(f"hmac {alg} {hx(k)} {hx(m)}"))
            want = (hmac.new(k, m, [hashlib.md5, hashlib.sha1][alg]).digest()
                    if alg <= 1 else b"")
            check(got == want, f"hmac alg {alg} key {len(k)} B msg {len(m)} B: "
                  f"{got.hex()} != {want.hex()}")
        elif op == 2:
            x = r.choice([rbytes(700), keys[r.randrange(len(keys))].priv])
            yc = r.randrange(6)
            y = (rbytes(200) if yc < 3 else
                 (P - r.randrange(3)).to_bytes(128, "big") if yc == 3 else
                 (P + r.randrange(1 << 20)).to_bytes(129, "big") if yc == 4 else
                 b"\x00" * r.randrange(4) + rbytes(140))
            got = unhx(call(f"dh {hx(x)} {hx(y)}"))
            want = str(pow(int.from_bytes(y, "big"), int.from_bytes(x, "big"), P)).encode()
            check(got == want, f"dh priv {len(x)} B remote {len(y)} B: {got[:40]} != {want[:40]}")
        elif op == 3:
            key = r.choice(keys)
            m = rbytes(3000)
            got = unhx(call(f"rsasign {hx(key.priv)} {hx(m)}"))
            check(got == key.sign(m), f"rsa sign ({key.k * 8} bits) of {len(m)} B")
        elif op == 4:
            key = r.choice(keys)
            m = rbytes(3000)
            s = key.sign(m)
            how = r.randrange(7)
            if how == 1:
                b = bytearray(s); b[r.randrange(len(b))] ^= 1 << r.randrange(8); s = bytes(b)
            elif how == 2:
                s = s[:r.randrange(len(s))]
            elif how == 3:
                s = s + r.randbytes(r.randrange(1, 4))
            elif how == 4:
                s = r.choice(keys).sign(m)
            elif how == 5:
                s = r.randbytes(key.k)
            elif how == 6:
                s = b"\x00" + s[1:] if r.random() < 0.5 else s
                m = m + b"x"
            got = call(f"rsaverify {hx(key.pub)} {hx(m)} {hx(s)}")
            want = key.verify(m, s)
            check(got == ("1" if want else "0"), f"rsa verify ({key.k * 8} bits), "
                  f"case {how}: {got}, the oracle {want}")
        elif op == 5:
            key = r.choice(keys)
            der = r.choice([key.pub, key.priv, rbytes(300), key.pub[:-1]])
            which = r.choice(["pub", "priv"])
            got = call(f"rsavalid {hx(der)} {which}")
            want = (der == key.pub and which == "pub") or (der == key.priv and which == "priv")
            check(got == ("1" if want else "0") or der not in (key.pub, key.priv),
                  f"rsa_{which} of a {len(der)}-byte DER: valid {got}")
        else:
            m = rbytes(100)
            check(call(f"rsasign {hx(rbytes(50))} {hx(m)}") == "-", "rsa sign under garbage")
            check(call(f"rsaverify {hx(rbytes(50))} {hx(m)} {hx(rbytes(128))}") == "0",
                  "rsa verify under garbage")
    p.stdin.close()
    rc = p.wait()
    check(rc == 0, f"crypto_diff exit {rc}")
    print(f"ok: {n} cases (seed {seed})")

if __name__ == "__main__":
    main()
