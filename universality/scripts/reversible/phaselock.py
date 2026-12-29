"""Phase lock (reversible.md section 2): a word that survives and grows at one
shift halts soon after its read shift changes.

For every program (no smaller period, a dead run, above threshold) and every
seed word up to length LMAX whose chain at shift 0 survives N passes and at
least doubles, switch the shift to each d != 0 at every generation of the chain
and count how many passes it survives at the constant shift d (capped at M).
Reports the largest lifetime after a switch seen, and every case that reaches
the cap.

    python3 phaselock.py NAME PMAX KMAX LMAX N M
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eternal import chain, emission  # noqa: E402
from garbage import canonical, THRESH  # noqa: E402


def lifetime(name, ks, d, w, M, cap=6000):
    for i in range(M):
        if len(w) > cap:
            return M
        x = emission(name, w, ks, d)
        if x is None:
            return i
        if not x:
            return -1  # vanished
        w = x
    return M


def run(name, pmax, kmax, lmax, N, M):
    c, dd = THRESH[name]
    worst = {}
    capped = []
    n_seed = 0
    for P in range(2, pmax + 1):
        seen = set()
        for ks in itertools.product(range(kmax + 1), repeat=P):
            ks = list(ks)
            if 0 not in ks or c * sum(ks) <= dd * P:
                continue
            cks = canonical(ks)
            if cks in seen:
                continue
            seen.add(cks)
            if any(P % q == 0 and ks == ks[q:] + ks[:q] for q in range(1, P)):
                continue
            for L in range(1, lmax + 1):
                for G in itertools.product((0, 1), repeat=L):
                    ch = chain(name, ks, 0, G, N)
                    if ch is None or len(ch[-1]) < 2 * L:
                        continue
                    n_seed += 1
                    for d in range(1, P):
                        for gi, w in enumerate(ch[1:], 1):
                            lt = lifetime(name, ks, d, w, M)
                            if lt >= M:
                                capped.append((tuple(ks), d, ''.join(map(str, G)), gi, len(w)))
                            worst[P] = max(worst.get(P, -1), lt)
        print(name, 'P', P, 'seeds so far', n_seed, 'longest life after a switch', worst.get(P), 'capped', len(capped), flush=True)
    return worst, capped


if __name__ == '__main__':
    name = sys.argv[1]
    pmax, kmax, lmax, N, M = map(int, sys.argv[2:7])
    worst, capped = run(name, pmax, kmax, lmax, N, M)
    for x in capped[:30]:
        print(x)
