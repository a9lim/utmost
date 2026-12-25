#!/usr/bin/env python3
"""Try a fixed ladder of labellings on a list of machines, cheapest first.

    python3 decidability/docket4x2/ladder.py LIST RESULTS.tsv CERTS.txt
        [--timeout S] [--conflicts N] [--jobs J] [--rungs windows,pairs,mixed,min]

Each rung is one call of the probe `examples/docket.rs` with refinements of
the default closed set; the first that gives a rank is saved to CERTS (the
probe checks the line it writes) and recorded in RESULTS with its options.
A machine with no rung that works is recorded as `none`, with the fewest
transitions any rung left. Machines already in RESULTS are skipped.

Rungs:
  windows  --lwin a --rwin b for (a, b) up to (3, 3), smallest product first
  pairs    one of has1, pe, p1, r1, c1 on each side (25 pairs)
  mixed    a parity on one side with a window of one or two cells on the other
  min      the windows again over the minimized closed set (--minimize)
"""
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DOCKET = os.path.join(ROOT, "target", "release", "examples", "docket")
PAR = ["has1", "pe", "p1", "r1", "c1"]

def rungs(names):
    out = []
    wins = [(1, 1), (2, 1), (1, 2), (2, 2), (3, 0), (0, 3), (3, 1), (1, 3), (3, 2), (2, 3), (3, 3)]
    def win(a, b):
        o = []
        if a:
            o += ["--lwin", str(a)]
        if b:
            o += ["--rwin", str(b)]
        return o
    for name in names:
        if name == "windows":
            out += [win(a, b) for a, b in wins]
        elif name == "pairs":
            out += [["--lprod", l, "--rprod", r] for l in PAR for r in PAR]
        elif name == "mixed":
            for p in PAR[1:]:
                for k in (1, 2):
                    out.append(["--lprod", p, "--rwin", str(k)])
                    out.append(["--rprod", p, "--lwin", str(k)])
        elif name == "min":
            out += [["--minimize"]] + [["--minimize"] + win(a, b) for a, b in [(1, 0), (0, 1)] + wins]
    return out

def one(spec, certs, timeout, conflicts, ladder):
    t0 = time.time()
    best = (10 ** 9, "")
    for opts in ladder:
        cmd = [DOCKET, spec] + opts + ["--quiet", "--conflicts", conflicts, "--save", certs]
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            continue
        if "saved to" in r.stdout:
            return spec, "found", " ".join(opts), time.time() - t0
        m = re.search(r"(\d+) levels over (\d+) transitions, (\d+) left", r.stdout)
        if m and int(m.group(3)) < best[0]:
            best = (int(m.group(3)), "%s: %s of %s left" % (" ".join(opts), m.group(3), m.group(2)))
        if r.returncode != 0 and "no closed set" in r.stderr:
            return spec, "error", "no closed set settles", time.time() - t0
    return spec, "none", best[1], time.time() - t0

def main():
    lst, results, certs = sys.argv[1:4]
    opts = dict(zip(sys.argv[4::2], sys.argv[5::2]))
    timeout = float(opts.get("--timeout", "60"))
    conflicts = opts.get("--conflicts", "300000")
    jobs = int(opts.get("--jobs", "1"))
    ladder = rungs(opts.get("--rungs", "windows,pairs,mixed").split(","))
    done = set()
    if os.path.exists(results):
        done = {l.split("\t")[0] for l in open(results)}
    machines = []
    for line in open(lst):
        spec = line.split("\t")[0].strip()
        if spec and spec != "machine" and not spec.startswith("#") and spec not in done:
            machines.append(spec)
    with ThreadPoolExecutor(jobs) as pool, open(results, "a") as out:
        for spec, what, how, secs in pool.map(lambda s: one(s, certs, timeout, conflicts, ladder), machines):
            out.write("%s\t%s\t%s\t%.1f\n" % (spec, what, how, secs))
            out.flush()

if __name__ == "__main__":
    main()
