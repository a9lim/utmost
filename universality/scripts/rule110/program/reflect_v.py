import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plib
from plib import st, LIB
k, S, K, X, j, D, T, every = sys.argv[1:9]
k, S, K, j, D, T, every = int(k), int(S), int(K), int(j), int(D), int(T), int(every)
w = plib.wvec(k, S)
items = plib.train(w, K)
t0 = max(v[0] for g, v in items) + 50
gL, vL = items[-1]
vC = plib.place_right(gL, vL, 'C2', 0, 40, t0)
items.append(('C2', vC))
if X != 'none':
    vX = plib.place_right('C2', vC, X, j, D, t0)
    items.append((X, vX))
f = st.Field(items, t0, margin=T + 400)
xc = st.instance_cells('C2', vC, t0, 0, 0)[1]
print('C2 at', xc)
done = 0
while done < T:
    f.run(every)
    done += every
    ids = plib.ids_window(f, xc - 2500, xc + D + 4000)
    non = [(n, a) for n, v, (a, b) in ids if n != 'A']
    nA = [a for n, v, (a, b) in ids if n == 'A']
    hi = max([a for n, a in non], default=-10**9)
    print(f.t, 'A right of last non-A:', sum(1 for a in nA if a > hi), '|', ' '.join('%s@%d' % (n, a - xc) for n, a in non), flush=True)
