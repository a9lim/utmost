"""Run `utmost rank <SPEC>` on a list of machines, one process each, with a
time limit per machine, and record which get a closed set and a rank.

usage: triage.py LIST OUT [--from I] [--to J] [--jobs N] [--limit SECONDS] [-- extra utmost rank options]

Appends to OUT one line per machine: machine, status (ranked, no-rank,
no-closed-set, timeout, error), seconds, and the last report line.
"""
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

BIN = "target/release/utmost"


def one(spec, limit, extra):
    t0 = time.time()
    try:
        p = subprocess.run([BIN, "rank", spec] + extra, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return spec, "timeout", time.time() - t0, ""
    out = (p.stdout + p.stderr).strip().splitlines()
    text = " | ".join(l.strip() for l in out if "rank found" in l or "NO RANK" in l or "error" in l or l.startswith("machine="))
    if "rank found and checked" in p.stdout:
        status = "ranked"
    elif "NO RANK" in p.stdout:
        status = "no-rank"
    elif "no closed set settles" in p.stderr:
        status = "no-closed-set"
    else:
        status = "error"
    return spec, status, time.time() - t0, text


def main():
    args = sys.argv[1:]
    extra = []
    if "--" in args:
        i = args.index("--")
        args, extra = args[:i], args[i + 1:]
    lst, out = args[0], args[1]
    opts = dict(zip(args[2::2], args[3::2]))
    lo, hi = int(opts.get("--from", 0)), int(opts.get("--to", 10**9))
    jobs, limit = int(opts.get("--jobs", 4)), float(opts.get("--limit", 60))
    specs = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("machine")][lo:hi]
    with ThreadPoolExecutor(jobs) as pool, open(out, "a") as f:
        for spec, status, secs, text in pool.map(lambda s: one(s, limit, extra), specs):
            f.write(f"{spec}\t{status}\t{secs:.2f}\t{text}\n")
            f.flush()


if __name__ == "__main__":
    main()
