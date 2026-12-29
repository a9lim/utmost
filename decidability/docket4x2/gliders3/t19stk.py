"""T19's macro run on two stacks of gaps (`4x2-gliders2.md` section 10).

`L`: the gaps left of the turn's 1, nearest first; `R`: the gaps right of it, nearest first; a
list ends where the tape goes blank.  With `L = (1^m, k, g, X)`:

  k = 0: halt;  L = 1^m: left;  k >= 2: Z(d = g+1, base = X, G = (0^(k-1), 2m) ++ R)
  Z: G0 missing -> glider;  G1 missing -> turn((1, d+G0) ++ base, ());
     G1 = 0 -> base = (d+G0) ++ base, d = 1, drop G0 G1;  G1 >= 1 -> turn((1, d+G0) ++ base, (G1-1) ++ G[2:])
  cyc: R = () and L = (1, 3, ...)

`python3 t19stk.py N` checks every turn of N random runs against the cell model `t19cells.py`.
"""
import random
import sys


def turn(L, R):
    m = 0
    while m < len(L) and L[m] == 1:
        m += 1
    if m == len(L):
        return ('left',)
    k = L[m]
    if k == 0:
        return ('halt',)
    if m + 1 < len(L):
        d = L[m + 1] + 1; base = L[m + 2:]
    else:
        d = None; base = []
    G = [0] * (k - 1) + [2 * m] + R
    i = 0
    while True:
        if i >= len(G):
            return ('glider',)
        top = None if d is None else d + G[i]
        newL = ([top] + base) if top is not None else []
        if i + 1 >= len(G):
            return ('T', [1] + newL, [])
        if G[i + 1] == 0:
            base = newL; d = 1; i += 2
            continue
        return ('T', [1] + newL, [G[i + 1] - 1] + G[i + 2:])


def run(L, R, limit=10 ** 6):
    tr = []
    for n in range(limit):
        tr.append((L, R))
        if R == [] and L[:2] == [1, 3]:
            return 'cyc', tr
        r = turn(L, R)
        if r[0] != 'T':
            return r[0], tr
        L, R = r[1], r[2]
    return 'limit', tr


def start_alpha(a):
    """the exempt start `0 1 0 a` (nearest first), R = ()."""
    L = []; g = 0
    for c in [0, 1, 0] + a:
        if c: L.append(g); g = 0
        else: g += 1
    return L, []


if __name__ == '__main__':
    from t19cells import run as crun, start, gaps
    rnd = random.Random(5)
    bad = 0
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    for it in range(N):
        a = [rnd.randint(0, 1) for _ in range(rnd.randint(0, 30))]
        f1, tr1 = run(*start_alpha(a))
        f2, tr2 = crun(*start(a))
        if f1 != f2 or tr1 != [gaps(S, x) for S, x in tr2]:
            bad += 1
            if bad < 4: print(a, f1, f2)
    print(N, 'runs,', bad, 'disagreements')
