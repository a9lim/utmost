"""Enumerate converters of the front's stream with satconv's encoding, one
period P = n (32, -32) + a (3, 2) at a time, and classify each distinct
output (blocking clauses on the output classes).

python satrun.py N A0 A1 W [lam_off] [maxout] [budget]
(scratch venv python; prints one line per output: a, objects, necklace in
arrival order, good)
"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import satconv                                   # noqa: E402
from satconv import st                           # noqa: E402
from srclib import identify_str, a_gaps, good_cyclic   # noqa: E402


def classify(outv, basis, T, X):
    d = abs(3 * X - 2 * T)
    x0 = 10 ** 6
    s = ''.join('1' if outv[st.reduce((0, x), basis)] else '0' for x in range(x0, x0 + 3 * d))
    ids = identify_str(s, 0, x0, d // 2, d // 2 + 2 * d)
    names = [n for n, v, ab in ids]
    lo = [z for z in ids if x0 + d <= z[2][0] < x0 + 2 * d]
    ks = a_gaps(ids)
    # one period of gaps (left to right), then arrival order
    i0 = next((i for i, z in enumerate(ids) if z[2][0] >= x0 + d), None)
    per = ks[i0:i0 + len(lo)] if i0 is not None else []
    arr = per[::-1]
    good = bool(arr) and None not in arr and good_cyclic(arr)
    from collections import Counter
    return Counter(n for n, v, ab in lo), tuple(arr), good


def run(N, A, W, lam_off=0, maxout=20, budget=3_000_000):
    from pysat.solvers import Solver
    b, cvar, ovar, basis, info = satconv.build(N, A, W, lam_off, verbose=False)
    T, X = info[0], info[1]
    s = Solver(name='cadical153', bootstrap_with=b.cl)
    seen = {}
    t0 = time.time()
    status = 'cap'
    for i in range(maxout):
        s.conf_budget(budget)
        ok = s.solve_limited()
        if ok is None:
            status = 'budget'
            break
        if not ok:
            status = 'UNSAT'
            break
        model = set(l for l in s.get_model() if l > 0)
        outv = {k: (v in model) for k, v in ovar.items()}
        objs, arr, good = classify(outv, basis, T, X)
        key = (tuple(sorted(objs.items())), arr)
        seen[key] = seen.get(key, 0) + 1
        print('  out', i, round(time.time() - t0, 1), 's', dict(objs), arr,
              'GOOD' if good else '', flush=True)
        s.add_clause([-v if v in model else v for v in ovar.values()])
    print('n', N, 'a', A, 'T', T, 'X', X, 'W', W, 'off', lam_off, status,
          'outputs', sum(seen.values()), round(time.time() - t0, 1), 's', flush=True)
    for (objs, arr), c in sorted(seen.items(), key=lambda z: -z[1]):
        print('   ', c, dict(objs), arr, flush=True)


if __name__ == '__main__':
    N, A0, A1, W = (int(a) for a in sys.argv[1:5])
    off = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    maxout = int(sys.argv[6]) if len(sys.argv) > 6 else 20
    budget = int(sys.argv[7]) if len(sys.argv) > 7 else 3_000_000
    for A in range(A0, A1 + 1):
        run(N, A, W, off, maxout, budget)
