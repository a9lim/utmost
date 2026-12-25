#!/usr/bin/env python3
"""Rerun `utmost rank` on a list of (4, 2) machines in small batches.

    python3 decidability/docket4x2/triage.py LIST OUTDIR [--limit S] [--batch K]
        [--threads T] [-- extra flags for utmost rank]

LIST is a file with a machine in the first column of each line. Each batch
writes OUTDIR/bNN.certs (certificates found, as --certs reads them),
OUTDIR/bNN.out (the machines left, with why) and OUTDIR/bNN.log. A batch
that already has a log is skipped, so the run can be restarted.
"""
import os
import subprocess
import sys
import time

def main():
    args = sys.argv[1:]
    extra = []
    if "--" in args:
        k = args.index("--")
        args, extra = args[:k], args[k + 1:]
    lst, outdir = args[0], args[1]
    opts = dict(zip(args[2::2], args[3::2]))
    limit = opts.get("--limit", "120")
    batch = int(opts.get("--batch", "12"))
    threads = opts.get("--threads", "3")
    machines = []
    for line in open(lst):
        spec = line.split("\t")[0].strip()
        if spec and spec != "machine" and not spec.startswith("#"):
            machines.append(spec)
    os.makedirs(outdir, exist_ok=True)
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    exe = os.path.join(root, "target", "release", "utmost")
    for b in range(0, len(machines), batch):
        tag = os.path.join(outdir, "b%02d" % (b // batch))
        if os.path.exists(tag + ".log"):
            continue
        with open(tag + ".list", "w") as f:
            f.write("\n".join(machines[b:b + batch]) + "\n")
        t0 = time.time()
        cmd = [exe, "rank", "4", "2", "--from", tag + ".list", "--time-limit", limit,
               "--threads", threads, "--certs-out", tag + ".certs", "--out", tag + ".out"] + extra
        with open(tag + ".log.part", "w") as log:
            subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
            log.write("# %.1f s\n" % (time.time() - t0))
        os.rename(tag + ".log.part", tag + ".log")

if __name__ == "__main__":
    main()
