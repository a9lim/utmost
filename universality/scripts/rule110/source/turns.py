"""The C2 loop against non-uniform single-A streams: which sequences of gap
classes does it absorb?

A train is given by its gap classes, listed from the plug outwards: gap i is
between the i-th and (i+1)-th A to arrive (A_0 arrives first).  Each gap is
a vector of class k_i with fixed-time spacing about S.  A_0 hits a C2.

python3 -I turns.py table [S]     # one turn: classes of gaps 1..4 vary,
                                  # gaps 0, 5, 6 fixed at k = 4; report the
                                  # stage reached and leaks
python3 -I turns.py seq k0,k1,... [S] [reps]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
from srclib import st, wvec, place_right, Field, probe_run


def build(ks, S, jc=0):
    """A's left to right: the last-arriving first.  ks[i] = class of the
    gap between arrivals i and i+1."""
    n = len(ks) + 1
    # positions from the right: A_0 rightmost at v=(0,0); A_{i+1} = A_i - w_i
    vs = [(0, 0)]
    for k in ks:
        w = wvec(k, S)
        t, x = vs[-1]
        vs.append((t - w[0], x - w[1]))
    vs = vs[::-1]
    t0 = max(v[0] for v in vs)
    items = [('A', v) for v in vs]
    vC = place_right('A', vs[-1], 'C2', jc, 30, t0=t0)
    items.append(('C2', vC))
    return items, vC, n


def run(ks, S, jc=0, extra=1500):
    items, vC, n = build(ks, S, jc)
    T = int(1.5 * n * S) + extra
    t0 = max(v[0] for g, v in items)
    f = Field(items, t0, margin=T + 200)
    a, b = st.core_at('C2', vC, f.t)
    devs, last, first = probe_run(f, b + 100, T)
    leak = first is not None and first < 1.5 * (n - 1) * S
    ids = f.identify(lo=f.trust + 2, hi=f.W - f.trust - 2)
    return leak, first, ids


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'table':
        S = int(sys.argv[2]) if len(sys.argv) > 2 else 100
        good = []
        for k1, k2, k3, k4 in product(range(6), repeat=4):
            ks = [4, k1, k2, k3, k4, 4, 4]
            # two turns: the second turn uniform k=4, so a leak in it is
            # caused by the first turn's leftovers
            ks2 = ks + [4] * 7
            leak, first, ids = run(ks2, S)
            if not leak:
                good.append((k1, k2, k3, k4))
        print(len(good), 'of 1296 absorbed:')
        for g in good:
            print(' ', g)
    else:
        ks = [int(a) for a in sys.argv[2].split(',')]
        S = int(sys.argv[3]) if len(sys.argv) > 3 else 100
        reps = int(sys.argv[4]) if len(sys.argv) > 4 else 1
        leak, first, ids = run(ks * reps, S)
        print('leak', leak, 'first', first)
        print([(n, a) for n, v, (a, b) in ids][-12:])
