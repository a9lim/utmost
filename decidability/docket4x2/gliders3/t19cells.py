"""T19 `1LA0RB_1LC1RA_0LD---_0RA0LC`: its macro run on a whole tape, the tape a set of 1 positions.

A turn at `x` is B on the 0 at `x`, about to write the turn's 1.  `step_turn` does the W pass
(erasing pairs `0 1`), the fill (T19's D0 -> 0RA writes `1 1` where T20 writes `1 0`), and the Z
pass cell by cell.  `gaps` reads a turn as two gap stacks.  `python3 t19cells.py N` checks fates
against gliders2's `t19mc.py` (the rules of `T19.lean`'s `Mc`) from N random exempt starts.
"""
import os
import random
import sys


def step_turn(S, x):
    S = set(S); S.add(x)
    p = x - 1
    while (p not in S) and (p - 1 in S):
        S.discard(p - 1); p -= 2
    if p in S:
        return ('halt',)
    if not any(q < p for q in S):
        return ('left',)
    S.add(p); S.add(p - 1)
    q = p - 2
    while q not in S:
        if not any(r < q for r in S):
            return ('left',)
        S.add(q); q -= 1
    S.discard(q)
    z = q + 1
    while True:
        if z not in S:
            return ('T', S, z)
        j = 0
        while (z + 1 + j) not in S:
            j += 1
            if not any(r > z + j for r in S):
                return ('glider',)
        S.discard(z); S.discard(z + 1 + j); S.add(z + j)
        z = z + j + 2


def iscyc(S, x):
    """the wall cycler: `1 0 0 0 1 0 [T]`, blank beyond."""
    return (not any(r > x for r in S) and x - 1 not in S and x - 2 in S
            and all(x - 3 - i not in S for i in range(3)) and x - 6 in S)


def run(S, x, limit=100000):
    tr = []
    for n in range(limit):
        tr.append((frozenset(S), x))
        if iscyc(S, x):
            return 'cyc', tr
        r = step_turn(S, x)
        if r[0] != 'T':
            return r[0], tr
        S, x = r[1], r[2]
    return 'limit', tr


def gaps(S, x):
    """the turn at `x` as (L, R): gaps nearest first, with the turn's 1 at `x`."""
    S = set(S) | {x}
    L = []; prev = x
    for p in sorted([p for p in S if p < x], reverse=True):
        L.append(prev - p - 1); prev = p
    R = []; prev = x
    for p in sorted([p for p in S if p > x]):
        R.append(p - prev - 1); prev = p
    return L, R


def start(a):
    """the exempt start: `a` (nearest first) beyond `0 1 0`, the turn at 0, blank to the right."""
    S = {-4 - i for i in range(len(a)) if a[i]}
    S.add(-2)
    return S, 0


if __name__ == '__main__':
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gliders2'))
    from t19mc import mc
    rnd = random.Random(1)
    bad = 0
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    for it in range(N):
        a = [rnd.randint(0, 1) for _ in range(rnd.randint(1, 30))]
        k1, n1 = mc([0, 1, 0] + a, [])
        k2, tr = run(*start(a))
        if k1 != k2:
            bad += 1
            if bad < 5: print(k1, k2, a)
    print(N, 'starts,', bad, 'disagreements')
