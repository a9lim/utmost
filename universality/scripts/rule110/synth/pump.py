"""Realise the compound model's type-level loop in Rule 110 itself.

Every loop finite/loops.py finds in the compound SRS (base + the ten
compounds) runs through one cycle:
    Ebar Bbar_w8n25 F -> B_w2n8 G1 C2 F       (Ebar + Bbar_w8n25, class (3, 9) of 6)
      -> B_w2n8 G1 Bbar_w8n25 F C1            (C2 + F)
      -> B_w2n8 F D2 A A F C1                 (G1 + Bbar_w8n25, class (4, 8) of 6)
      -> ... -> B_w2n8 C2 Ebar Bbar_w8n25 F C1
so the seed comes back between a C2 and a C1, with a B_w2n8 sent left: a
puffer, i.e. a new engine, if Rule 110's phases allow it.  The first class
is chosen; the F is placed right of the Bbar_w8n25 at every time-phase j
and gap, which steps the C2 + F class and everything after it.  Each
placement runs T steps in the exact CA; reported: the objects at the end,
and how many stationary C's are left (a realised loop leaves one C2 and one
C1 per turn).

python3 -I pump.py BASE.pkl COMP.pkl [T] [gap_max] [gap_step] [gap_min]
"""
import os
import pickle
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
for sub in ('swap', 'literature', 'source'):
    sys.path.insert(0, os.path.join(HERE, '..', sub))
import st                     # noqa: E402
import lib2                   # noqa: E402,F401
import hreg                   # noqa: E402,F401
import srclib                 # noqa: E402

data = {}
for pk in sys.argv[1:3]:
    d = pickle.load(open(pk, 'rb'))
    for name, (fam, w, core, p, dd) in d['lib'].items():
        if name not in st.LIB:
            st.LIB[name] = st.GType(name, core, p, dd, fam, w)
    data.update(d['data'])
T = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
gmax = int(sys.argv[4]) if len(sys.argv) > 4 else 120
gstep = int(sys.argv[5]) if len(sys.argv) > 5 else 3
gmin = int(sys.argv[6]) if len(sys.argv) > 6 else 0

v1, v2, out, ok = data[('Ebar', 'Bbar_w8n25')][(3, 9)]
print('Ebar + Bbar_w8n25 (3, 9):', [n for n, v in out])
pF = st.LIB['F'].p
tally = Counter()
TRACE = os.environ.get('TRACE')
ntr = [0]
finals = Counter()
best = []
for j in range(pF):
    for gap in range(gmin, gmax + 1, gstep):
        try:
            vF = srclib.place_right('Bbar_w8n25', v2, 'F', j, gap)
            items = [('Ebar', v1), ('Bbar_w8n25', v2), ('F', vF)]
            f = st.Field(items, max(v[0] for g, v in items), T=T)
        except (ValueError, KeyError) as e:
            tally['skip'] += 1
            continue
        f.run(T)
        ids = f.identify(lo=0, hi=f.W)
        names = [n for n, v, ab in ids]
        nC = sum(1 for n in names if n in ('C1', 'C2', 'C3'))
        seed_back = any(names[k:k + 3] == ['Ebar', 'Bbar_w8n25', 'F'] for k in range(len(names)))
        tally[(nC, seed_back)] += 1
        finals[' '.join(names)] += 1
        if TRACE and ' '.join(names).endswith(TRACE) and ntr[0] < 2:
            ntr[0] += 1
            g = st.Field(items, max(v[0] for g_, v in items), T=T)
            print('TRACE j=%d gap=%d' % (j, gap))
            for q in range(20):
                g.run(T // 20)
                print('   t+%5d: %s' % ((q + 1) * (T // 20), ' '.join('%s@%d' % (n, ab[0]) for n, v, ab in g.identify(lo=0, hi=g.W))))
        if nC >= 3 or seed_back:
            best.append((j, gap, nC, seed_back, ' '.join(names)))
print(dict(tally))
for k, c in finals.most_common(12):
    print('%5d  %s' % (c, k))
for b in best[:40]:
    print(*b)
