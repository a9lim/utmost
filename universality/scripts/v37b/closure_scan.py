"""Section 3: does the D0L-on-windows state close for finite-carry programs
with entries 0 or 1?  For each program, the smallest window W (up to WMAX)
with no conflict over RUNS runs, or None.  Runs that halt early contribute
little; the count of pairs is printed so a vacuous pass shows.

    python3 closure_scan.py P SIGMA LAM WMAX RUNS NPROG [seed]
"""
import itertools
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inherit import check, survivors  # noqa: E402


def programs(P, sigma, rng, nprog, need_small=True):
    seen = set()
    out = []
    tries = 0
    while len(out) < nprog and tries < 200000:
        tries += 1
        cuts = sorted(rng.randint(0, sigma) for _ in range(P - 1))
        qs = [b - a for a, b in zip([0] + cuts, cuts + [sigma])]
        if need_small and min(qs) > 1:
            continue
        k = min(tuple(qs[i:] + qs[:i]) for i in range(P))
        if k in seen:
            continue
        seen.add(k)
        out.append(list(k))
    return out


if __name__ == '__main__':
    P, sigma, lam, wmax, runs, nprog = map(int, sys.argv[1:7])
    seed = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    rng = random.Random(seed)
    N = P
    for qs in programs(P, sigma, rng, nprog):
        res = None
        words = survivors(qs, runs, 20000, random.Random(7))
        if not words:
            print(qs, 'no surviving start in 4000 tries', flush=True)
            continue
        for W in range(1, wmax + 1):
            pairs, conf, nst = check(qs, N, W, lam, runs, nmax=20000, words=words)
            if conf == 0:
                res = (W, pairs, nst)
                break
        print(qs, 'closes at', res if res else ('none up to', wmax, 'pairs', pairs, 'conflicts', conf), flush=True)
