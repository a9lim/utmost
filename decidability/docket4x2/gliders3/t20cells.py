"""T20 `1LA0RB_1LC1RA_0LD---_1LA0LC`: its macro run on a whole tape, the tape a set of 1 positions.

A turn at `x` is B on the 0 at `x`, about to write the turn's 1.  `step_turn` does the W pass, the
F pass and the Z pass cell by cell; `run` follows turns to a fate.  `python3 t20cells.py N` checks
fates against gliders2's `t20mc.py` (the rules of `T20.lean`'s `Mc`) from N random exempt starts."""
import sys, random

def step_turn(S, x):
    # S: set of 1 positions; turn at x (x not in S). returns ('halt'|'left'|'glider'|'cyc', ...) or ('T', S', x', zinfo)
    S = set(S)
    S.add(x)  # turn writes 1
    # W pass leftward from x-1
    p = x - 1
    m = 0
    while (p not in S) and (p - 1 in S):
        # pair 0 1: erase
        S.discard(p - 1)
        p -= 2
        m += 1
    if p in S:
        return ('halt',)
    # p is 0, p-1?
    if not any(q < p for q in S):
        return ('left',)
    if (p - 1) in S:
        raise Exception('should not happen')
    # p, p-1 zeros: C writes 0 at p, D writes 1 at p-1, F from p-2
    S.add(p - 1)
    q = p - 2
    while q not in S:
        if not any(r < q for r in S):
            return ('left',)
        S.add(q)
        q -= 1
    # q is a 1: write 0, Z pass from q+1
    S.discard(q)
    z = q + 1
    while True:
        if z not in S:
            return ('T', S, z)
        # chunk 1 0^j 1
        j = 0
        while (z + 1 + j) not in S:
            j += 1
            if not any(r > z + j for r in S):
                return ('glider',)
        S.discard(z)
        S.discard(z + 1 + j)
        S.add(z + j)
        z = z + j + 2

def show(S, x, lo, hi):
    out = []
    for p in range(lo, hi + 1):
        c = '1' if p in S else '.'
        if p == x:
            c = '[' + ('1' if p in S else '0') + ']'
        out.append(c)
    return ''.join(out)

def run(S, x, limit=10000, verbose=True, lo=None, hi=None):
    S = set(S)
    tr = []
    for n in range(limit):
        wall = max(S) if S else x
        tr.append((frozenset(S), x))
        # wall cycler check: 1 0000 1 0 [T] blank beyond
        if not any(r > x for r in S) and x - 1 not in S and x - 2 in S and all(x - 3 - i not in S for i in range(4)) and x - 7 in S:
            return 'cyc', tr
        r = step_turn(S, x)
        if r[0] != 'T':
            return r[0], tr
        S, x = r[1], r[2]
    return 'limit', tr

if __name__ == '__main__':
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gliders2'))
    from t20mc import mc
    rnd = random.Random(1)
    bad = 0
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    for it in range(N):
        L = rnd.randint(1, 30)
        w = [rnd.randint(0, 1) for _ in range(L)]
        s = rnd.randint(0, 1)
        S = {i - L for i in range(L) if w[i]}
        if s == 0:
            S.add(1); x = 0
            k1, n1 = mc(list(reversed(w)), [1])
        else:
            S.add(0); x = 2
            k1, n1 = mc([0, 1] + list(reversed(w)), [])
        k2, tr = run(S, x)
        if k1 != k2:
            bad += 1
            if bad < 5: print(k1, k2, w, s)
    print(N, 'starts,', bad, 'disagreements')
