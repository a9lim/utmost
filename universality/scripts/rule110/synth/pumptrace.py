"""Follow one placement of pump.py for a long run: every DT steps, the
objects and their x (cells), and the count of stationary C's.

python3 -I pumptrace.py BASE.pkl COMP.pkl J GAP T DT
"""
import os
import pickle
import sys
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
j, gap, T, DT = (int(a) for a in sys.argv[3:7])
v1, v2, out, ok = data[('Ebar', 'Bbar_w8n25')][(3, 9)]
vF = srclib.place_right('Bbar_w8n25', v2, 'F', j, gap)
items = [('Ebar', v1), ('Bbar_w8n25', v2), ('F', vF)]
f = st.Field(items, max(v[0] for g, v in items), T=T)
for q in range(T // DT):
    f.run(DT)
    ids = f.identify(lo=0, hi=f.W)
    nC = sum(1 for n, v, ab in ids if n in ('C1', 'C2', 'C3'))
    print('t+%6d nC=%d  %s' % ((q + 1) * DT, nC, ' '.join('%s@%d' % (n, ab[0]) for n, v, ab in ids)), flush=True)
