"""Realise a type-level SRS loop in Rule 110 itself.

The dilute-model loop found by loops.py:
    C1 D2 Bbar -> C1 B G1 F AAA      (D2 + Bbar, 3 of 6 classes)
               -> C2 G1 F AAA        (C1 + B, its only class)
               -> Ebar C1 D2 A F AAA (C2 + G1, class (4, 1) of 7)
               -> Ebar C1 D2 Bbar C2 AAA   (A + F, class (2, 26) of 6)
The D2 + Bbar class is chosen, and C1 is put on the B's world-line m
periods down it, which keeps the C1 + B class and steps the G1 + C2
class; after that everything is forced.  Each choice is run in the CA
and the objects are listed at checkpoints.

python3 -I bouncer.py BASE.pkl [m_lo m_hi T]
"""
import os
import pickle
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'literature'))
import st                     # noqa: E402
import lib2                   # noqa: E402,F401
import hreg                   # noqa: E402,F401

d = pickle.load(open(sys.argv[1], 'rb'))
for name, (fam, w, core, p, dd) in d['lib'].items():
    if name not in st.LIB:
        st.LIB[name] = st.GType(name, core, p, dd, fam, w)
m_lo, m_hi, T = (int(a) for a in sys.argv[2:5]) if len(sys.argv) > 4 else (0, 14, 6000)
db = d['data'][('D2', 'Bbar')]
(c1b,) = [v for c, v in d['data'][('C1', 'B')].items()]
rC = (c1b[1][0] - c1b[0][0], c1b[1][1] - c1b[0][1])     # vB - vC1 in the catalog run
for c, (v1, v2, out, ok) in sorted(db.items()):
    names = [n for n, v in out]
    if 'G1' not in names:
        continue
    vB = [v for n, v in out if n == 'B'][0]
    for m in range(m_lo, m_hi):
        vC = st.canon('C1', (vB[0] - rC[0] + 4 * m, vB[1] - rC[1] - 2 * m))
        items = [('C1', vC), ('D2', v1), ('Bbar', v2)]
        try:
            f = st.Field(items, max(v[0] for g, v in items), T=T)
        except ValueError as e:
            print(c, m, 'skip:', e)
            continue
        line = []
        for k in range(8):
            f.run(T // 8)
            ids = f.identify(lo=0, hi=f.W)
            line.append(' '.join(n for n, v, ab in ids))
        print('D2+Bbar %s m=%2d' % (c, m))
        for k, l in enumerate(line):
            print('    t+%5d: %s' % ((k + 1) * (T // 8), l))
        sys.stdout.flush()
