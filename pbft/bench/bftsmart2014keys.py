#!/usr/bin/env python3

"BFTSMART-COMPARE: the key material of the server's --unsafe-macs mode,"

import argparse
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys

DH_P = int(
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD1"
    "29024E088A67CC74020BBEA63B139B22514A08798E3404DD"
    "EF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245"
    "E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED"
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381"
    "FFFFFFFFFFFFFFFF", 16)
DH_G = 2

def java_bytes(x):
    return x.to_bytes(x.bit_length() // 8 + 1, "big")

def rsa_key(path):
    subprocess.run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt",
                    "rsa_keygen_bits:1024", "-outform", "DER", "-out", str(path)],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    pub = subprocess.run(["openssl", "pkey", "-inform", "DER", "-in", str(path),
                          "-pubout", "-outform", "DER"], check=True,
                         stdout=subprocess.PIPE).stdout
    return pub

def dh_value(path):
    der = pathlib.Path(path).read_bytes()
    pub = java_bytes(pow(DH_G, int.from_bytes(der, "big"), DH_P))
    sig = subprocess.run(["openssl", "dgst", "-sha1", "-sign", str(path),
                          "-keyform", "DER", "-binary"], input=pub, check=True,
                         stdout=subprocess.PIPE).stdout
    return {"pub": pub.hex(), "sig": sig.hex()}

def generate(outdir, n, replicas, clients_rsa):
    out = pathlib.Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    who = [e for e in range(n) if e < replicas or clients_rsa]
    pubs = [""] * n
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        for e, pub in zip(who, ex.map(lambda e: rsa_key(out / ("rsa%d.der" % e)),
                                      who)):
            pubs[e] = pub.hex()
        dh = list(ex.map(lambda e: dh_value(out / ("rsa%d.der" % e)),
                         range(replicas))) + [None] * (n - replicas)
    (out / "rsapub.json").write_text(json.dumps(pubs) + "\n")
    (out / "dh.json").write_text(json.dumps(dh) + "\n")
    os.chmod(out, 0o700)

def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--outdir", required=True)
    p.add_argument("--num", type=int, required=True)
    p.add_argument("--replicas", type=int, required=True)
    p.add_argument("--clients-rsa", action="store_true")
    a = p.parse_args()
    generate(a.outdir, a.num, a.replicas, a.clients_rsa)
    return 0

if __name__ == "__main__":
    sys.exit(main())
