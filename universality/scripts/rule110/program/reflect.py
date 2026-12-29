"""Does a driven plug reflect?  A C2 fed by a pluggable single-A train (the
C2 loop, eventD lane) is hit from the right by a left-mover X.  Report what
leaves to the right afterwards and whether the plug keeps the right side
dark.

python3 -I reflect.py k S K X D T [j ...]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plib
from plib import st, LIB

RIGHT = ('A', 'D1', 'D2')


def run(k, S, K, X, j, D, T, every=500, verbose=False):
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
    hist = []
    done = 0
    while done < T:
        f.run(every)
        done += every
        ids = plib.ids_window(f, xc - 2500, xc + D + 3000)
        hist.append((f.t, ids))
    # plug = leftmost non-A object; right side = everything right of the
    # rightmost non-right-mover
    t, ids = hist[-1]
    non = [(n, a) for n, v, (a, b) in ids if not n.startswith('A') and n not in ('D1', 'D2')]
    if not non:
        return 'no plug', [], None
    hi = max(a for n, a in non)
    right = [(n, a) for n, v, (a, b) in ids if a > hi]
    # darkness: count A's right of the plug in the last 3 snapshots
    counts = []
    for t, ids2 in hist[-4:]:
        non2 = [a for n, v, (a, b) in ids2 if not n.startswith('A') and n not in ('D1', 'D2')]
        if non2:
            h2 = max(non2)
            counts.append(sum(1 for n, v, (a, b) in ids2 if a > h2 and n.startswith('A')))
    nonames = ' '.join('%s@%d' % p for p in non)
    return nonames, right, counts


if __name__ == '__main__':
    k, S, K = (int(a) for a in sys.argv[1:4])
    X = sys.argv[4]
    D, T = int(sys.argv[5]), int(sys.argv[6])
    js = [int(a) for a in sys.argv[7:]] or range(LIB[X].p)
    for j in js:
        non, right, counts = run(k, S, K, X, j, D, T)
        print('j=%d plug: %s | right: %s | A-right counts %s' % (
            j, non, ' '.join('%s@%d' % p for p in right) or '-', counts), flush=True)
