#!/usr/bin/env python3
"""Try a fixed ladder of labellings on a list of machines, cheapest first.

    python3 decidability/docket4x2/ladder.py LIST RESULTS.tsv CERTS.txt
        [--timeout S] [--conflicts N] [--first N] [--jobs J]
        [--rungs quick,minquick,runs,windows,pairs,mixed,min]

Each rung is one call of the probe `examples/docket.rs` with refinements of
the default closed set; the first that gives a rank is saved to CERTS (the
probe checks the line it writes) and recorded in RESULTS with its options.
A second column of LIST that starts with `--` holds options put before every
rung's own, for a machine whose closed set is given (`fixset.py`); the first
rung is then those options alone.
A machine with no rung that works is recorded as `none`, with the fewest
transitions any rung left. Machines already in RESULTS are skipped.

Rungs:
  windows  --lwin a --rwin b for (a, b) up to (3, 3), smallest product first
  pairs    one of has1, pe, p1, r1, c1 on each side (25 pairs)
  mixed    a parity on one side with a window of one or two cells on the other
  min      the windows again over the minimized closed set (--minimize)
  quick    the labellings that settled most machines of the sample: one or
           two cells on one side, one on both, q3 and q2 on both, two on both
  minquick the quick rungs over the minimized closed set (--minimize)
  blocks   the automata of `block.py` for `0* (10)^a w` and `0* 1^a w`, and
           the one that remembers how the alternating stretch next to the
           head began (at the blank end, after 11, after 00), on either
           side and on both
  deep     three labellings (one cell both sides, two cells both sides, q3
           both sides) meant for a long search: use with --conflicts 2000000
  runs     qK and zK for K = 2, 3, 4 on both sides, on one, and one of each:
           qK is the length modulo K of the run of ones next to the head,
           with whether the half-tape is that run alone; zK the length
           modulo K of the run of blanks next to the head on a half-tape
           that is not blank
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

def table(rows):
    return "/".join(",".join(map(str, r)) for r in rows)

def q(k):
    """Run of ones at the head end modulo k; states 0 blank, 1..k a pure run
    (k for a multiple of k), k+1 ends in a blank, k+2..2k+1 a run after one."""
    rows = [[0, 1]]
    for i in range(1, k + 1):
        rows.append([k + 1, i % k + 1])
    rows.append([k + 1, k + 2])
    for i in range(1, k + 1):
        rows.append([k + 1, k + 2 + i % k])
    return table(rows)

def z(k):
    """Run of blanks at the head end modulo k on a half-tape that is not
    blank; states 0 blank, 1 ends in a one, 2..k+1 the run's length."""
    rows = [[0, 1], [2, 1]]
    for i in range(1, k + 1):
        rows.append([2 + i % k, 1])
    return table(rows)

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
        elif name == "quick":
            out += [win(0, 1), win(1, 0), win(1, 1), win(0, 2), win(2, 0)]
            out += [["--lprod", q(k), "--rprod", q(k)] for k in (3, 2)]
            out += [win(2, 2)]
        elif name == "minquick":
            out += [["--minimize"]] + [["--minimize"] + r for r in rungs(["quick"])]
        elif name == "runs":
            for k in (3, 2, 4):
                out.append(["--lprod", q(k), "--rprod", q(k)])
                out.append(["--lprod", q(k)])
                out.append(["--rprod", q(k)])
            for k in (3, 2, 4):
                out.append(["--lprod", z(k), "--rprod", z(k)])
                out.append(["--lprod", z(k)])
                out.append(["--rprod", z(k)])
                out.append(["--lprod", q(k), "--rprod", z(k)])
                out.append(["--lprod", z(k), "--rprod", q(k)])
        elif name == "blocks":
            import block
            mode = "0,1/2,3/5,1/4,3/5,3/5,6/5,3"
            labs = [mode, block.table("10", 1), block.table("1", 2), block.table("10", 2)]
            for a in labs:
                out += [["--lprod", a], ["--rprod", a], ["--lprod", a, "--rprod", a]]
            out += [["--lprod", mode, "--rprod", mode] + win(1, 1)]
        elif name == "deep":
            out += [win(1, 1), win(2, 2), ["--lprod", q(3), "--rprod", q(3)]]
        elif name == "min":
            out += [["--minimize"]] + [["--minimize"] + win(a, b) for a, b in [(1, 0), (0, 1)] + wins]
    return out

def one(item, certs, timeout, conflicts, first, ladder):
    spec, base = item
    if base:
        ladder = [base] + [base + r for r in ladder if "--minimize" not in r]
    t0 = time.time()
    best = (10 ** 9, "")
    for opts in ladder:
        cmd = [DOCKET, spec] + opts + ["--quiet", "--conflicts", conflicts, "--first", first, "--save", certs]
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
    first = opts.get("--first", "50000")
    ladder = rungs(opts.get("--rungs", "windows,pairs,mixed").split(","))
    done = set()
    if os.path.exists(results):
        done = {l.split("\t")[0] for l in open(results)}
    machines = []
    for line in open(lst):
        spec = line.split("\t")[0].strip()
        cols = line.rstrip("\n").split("\t")
        base = cols[1].split() if len(cols) > 1 and cols[1].startswith("--") else []
        if spec and spec != "machine" and not spec.startswith("#") and spec not in done:
            machines.append((spec, base))
    with ThreadPoolExecutor(jobs) as pool, open(results, "a") as out:
        for spec, what, how, secs in pool.map(lambda s: one(s, certs, timeout, conflicts, first, ladder), machines):
            out.write("%s\t%s\t%s\t%.1f\n" % (spec, what, how, secs))
            out.flush()

if __name__ == "__main__":
    main()
