#!/usr/bin/env python3
"""Complete a closed set that leaves starts unresolved, by their cyclers.

    fixset.py SPEC [--span G] [--rounds R] [-- extra docket flags]

`docket SPEC --growth G` lists start configurations up to span G (default 9)
that neither halt nor enter the default closed set. Each is followed into
its cycle (`cycler.py`) and the cycle's shapes are added to the side
automata (`--lprod`, `--rprod`, `--regrow`); this is repeated until nothing
is unresolved or R rounds (default 4) have passed. Prints the docket options
that give the completed set, or `FAILED` with what is still unresolved.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DOCKET = os.path.join(ROOT, "target", "release", "examples", "docket")


def main():
    args = sys.argv[1:]
    extra = []
    if "--" in args:
        k = args.index("--")
        args, extra = args[:k], args[k + 1:]
    spec = args[0]
    opts = dict(zip(args[1::2], args[2::2]))
    span, rounds = opts.get("--span", "9"), int(opts.get("--rounds", "4"))
    seeds, sides = [], []
    for _ in range(rounds + 1):
        r = subprocess.run([DOCKET, spec] + extra + sides + ["--growth", span], capture_output=True, text=True)
        new = [s for s in re.findall(r"unresolved start: (\S+)", r.stdout) if s not in seeds]
        counts = re.search(r"unresolved: (.*)", r.stdout)
        if counts and not any(int(x) for x in counts.group(1).split()):
            print(" ".join(extra + sides))
            return
        if not new:
            break
        added = 0
        for s in new:
            c = subprocess.run([sys.executable, os.path.join(HERE, "cycler.py"), spec] + seeds + [s] + ["--prod"],
                               capture_output=True, text=True)
            if c.returncode == 0 and c.stdout.strip():
                seeds.append(s)
                sides = c.stdout.split()
                added += 1
        if not added:
            break
    print("FAILED: unresolved %s; seeds %s" % (counts.group(1) if counts else "?", " ".join(seeds)))
    sys.exit(1)


if __name__ == "__main__":
    main()
