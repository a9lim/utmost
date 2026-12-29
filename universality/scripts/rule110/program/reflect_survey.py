"""Survey: a pluggable single-A train (class k, spacing S) plugged by a C2;
a left-mover X (every phase, several distances) hits the plug.  Outcome
per run: whether the right side is dark at the end (plug alive), and the
right-movers it emitted (objects right of the plug that are A-family or D).

python3 -I reflect_survey.py k S K T X1,X2,... D1,D2,...
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plib
from plib import st, LIB


def one(k, S, K, X, j, D, T, every=1000):
    w = plib.wvec(k, S)
    items = plib.train(w, K)
    t0 = max(v[0] for g, v in items) + 50
    gL, vL = items[-1]
    vC = plib.place_right(gL, vL, 'C2', 0, 40, t0)
    items.append(('C2', vC))
    vX = plib.place_right('C2', vC, X, j, D, t0)
    items.append((X, vX))
    f = st.Field(items, t0, margin=T + 400)
    xc = st.instance_cells('C2', vC, t0, 0, 0)[1]
    snaps = []
    done = 0
    while done < T:
        f.run(every)
        done += every
        if done >= T - 3 * every:
            snaps.append(plib.ids_window(f, xc - 3000, xc + D + 2 * T // 3 + 600))
    res = []
    for ids in snaps:
        slow = [a for n, v, (a, b) in ids if not (n.startswith('A') or n in ('D1', 'D2'))]
        if not slow:
            res.append(None)
            continue
        hi = max(slow)
        rm = sorted(n for n, v, (a, b) in ids if a > hi)
        res.append((min(slow), hi, tuple(rm)))
    return res


if __name__ == '__main__':
    k, S, K, T = (int(a) for a in sys.argv[1:5])
    Xs = sys.argv[5].split(',')
    Ds = [int(a) for a in sys.argv[6].split(',')]
    for X in Xs:
        tally = Counter()
        for j in range(LIB[X].p):
            for D in Ds:
                res = one(k, S, K, X, j, D, T)
                if any(r is None for r in res):
                    tally['plug gone'] += 1
                    continue
                rms = [r[2] for r in res]
                dark = len(set(len(r) for r in rms)) == 1
                key = ('alive' if dark else 'leaking') + ' out=' + (' '.join(rms[-1]) or '-')
                tally[key] += 1
        print(X, dict(tally), flush=True)
