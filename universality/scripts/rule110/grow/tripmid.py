"""The tight (35, 259) pair in the middle of a unary tape, crossed by X
data, exact CA: what the B~w2 it sends left does to the chars before it.

python3 tripmid.py nleft nright T [ndata]
"""
import sys
import glib
import slib
import st

if __name__ == '__main__':
    nl, nr, T = map(int, sys.argv[1:4])
    nd = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    ds = [21] * nl + [35] + [21] * (nr + 1)
    Ls = [273 + 42 * 25] * nl + [259] + [273 + 42 * 25] * (nr + 1)
    chars = [('Ebar', (0, 0))]
    v = (0, 0)
    for L, d in zip(Ls, ds):
        w = glib.pair_vector(d, L)
        v = st.canon('Ebar', (v[0] + w[0], v[1] + w[1]))
        chars.append(('Ebar', v))
    vA = slib.A_for_class(80, (0, 0), back=240)
    As = [('A', slib.A_at(slib.phi(vA) + 228 * k)) for k in range(nd - 1, -1, -1)]
    items = As + chars
    t0 = max(vv[0] for n, vv in items)
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    for step in range(0, T, T // 6):
        f.run(T // 6)
        out = f.identify()
        print('t=%5d' % (step + T // 6), ' '.join('%s@%d' % (n, ab[0]) for n, v, ab in out))
