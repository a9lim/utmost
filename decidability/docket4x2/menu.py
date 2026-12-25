#!/usr/bin/env python3
"""Try the labelling menu of `examples/docket.rs` on a list of machines.

    python3 decidability/docket4x2/menu.py LIST RESULTS.tsv CERTS.txt [--timeout S]
        [--jobs J] [-- extra docket flags, e.g. --minimize]

For each machine: `docket SPEC --menu` (every menu labelling on the left, on
the right and on both, over the default closed set). If one gives a rank, the
probe is run again with that labelling and `--save CERTS`. RESULTS gets one
line a machine: the machine, `found` / `none` / `timeout` / `error`, the
options that worked or the best counts the menu printed, and the seconds.
Machines already in RESULTS are skipped.
"""
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DOCKET = os.path.join(ROOT, "target", "release", "examples", "docket")

def options(left, right):
    out = []
    if left != "-":
        out += ["--lprod", left]
    if right != "-":
        out += ["--rprod", right]
    return out

def one(spec, certs, timeout, extra):
    t0 = time.time()
    try:
        r = subprocess.run([DOCKET, spec, "--menu"] + extra, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as e:
        text = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        lines = [l.strip() for l in text.splitlines() if " left" in l]
        best = min(lines, key=lambda l: int(l.split(",")[1].split()[0]), default="")
        return spec, "timeout", best, time.time() - t0
    if r.returncode != 0:
        return spec, "error", r.stderr.strip().replace("\n", " "), time.time() - t0
    for line in r.stdout.splitlines():
        if "RANK FOUND" in line:
            head = line.split(":")[0].split()
            left, right = head[0].split("=")[1], head[1].split("=")[1]
            opts = options(left, right) + extra
            s = subprocess.run([DOCKET, spec] + opts + ["--quiet", "--save", certs], capture_output=True, text=True)
            ok = "saved to" in s.stdout
            return spec, "found" if ok else "error", " ".join(opts) + ("" if ok else " (save failed)"), time.time() - t0
    best = [l for l in r.stdout.splitlines() if l.startswith("best:")]
    return spec, "none", best[0] if best else "", time.time() - t0

def main():
    args = sys.argv[1:]
    extra = []
    if "--" in args:
        k = args.index("--")
        args, extra = args[:k], args[k + 1:]
    lst, results, certs = args[:3]
    opts = dict(zip(args[3::2], args[4::2]))
    timeout = float(opts.get("--timeout", "120"))
    jobs = int(opts.get("--jobs", "1"))
    done = set()
    if os.path.exists(results):
        done = {l.split("\t")[0] for l in open(results)}
    machines = []
    for line in open(lst):
        spec = line.split("\t")[0].strip()
        if spec and spec != "machine" and not spec.startswith("#") and spec not in done:
            machines.append(spec)
    with ThreadPoolExecutor(jobs) as pool, open(results, "a") as out:
        for spec, what, how, secs in pool.map(lambda s: one(s, certs, timeout, extra), machines):
            out.write("%s\t%s\t%s\t%.1f\n" % (spec, what, how, secs))
            out.flush()

if __name__ == "__main__":
    main()
