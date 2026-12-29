"""Several parked C's fed by a uniform single-A train: do they form a bound
cluster in which tokens cross each other (a multi-token C2 loop), and what
leaves to the right?

python3 -I tokens.py k S K T every  C2:j:gap  C2:j:gap ...
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plib
from plib import st

k, S, K, T, every = (int(a) for a in sys.argv[1:6])
specs = []
for a in sys.argv[6:]:
    n, j, g = a.split(':')
    specs.append((n, int(j), int(g)))
w = plib.wvec(k, S)
items = plib.train(w, K)
t0 = max(v[0] for g, v in items) + 7
for n, j, g in specs:
    gL, vL = items[-1]
    items.append((n, plib.place_right(gL, vL, n, j, g, t0)))
f = st.Field(items, t0, margin=T + 400)
xc = st.instance_cells(items[K][0], items[K][1], t0, 0, 0)[1]
print('w', w, 'class', plib.kclass(w), 'cluster starts at', xc, flush=True)
done = 0
clo, chi = xc, xc
while done < T:
    f.run(every)
    done += every
    ids = plib.ids_window(f, clo - every - 1500, chi + 2 * every + 1500)
    non = [(n, a) for n, v, (a, b) in ids if n != 'A']
    if not non:
        print(f.t, 'no non-A objects in window', flush=True)
        continue
    lo = min(a for n, a in non)
    hi = max(a for n, a in non)
    clo, chi = lo, hi
    right = sum(1 for n, v, (a, b) in ids if n == 'A' and a > hi)
    print(f.t, 'span', lo, hi, 'A right', right, ' '.join('%s@%d' % p for p in non), flush=True)
