"""The read point as a reaction, exact CA: a uniform stream of K single A's
(exact phi gap g) from the left against a tape of Ebars (d = 21 between
chars unless given), the first A at class c1 against char 1.  Char j+1 is
at L_j from char j (L in 15ths of a cell; at fixed d one value every 42).

Reports what leaves: data (A's right of everything at the end), the
left-moving exhaust, and what stays (Ebar-speed or slower).  Sweeping the
spacing of char 2 over consecutive L (one A-period step each) at fixed
everything else shows whether the read point sees spacing.

python3 readpt.py g c1 K L2[,L3,...] [d2,d3,...]
python3 readpt.py sweep g c1 K L0 nsteps [Lfar]   (char 2 at L0 + 42 n;
                                                   a far char 3 if Lfar)
"""
import sys
import slib
import st
from st import LIB


def tape_items(g, c1, K, Ls, ds=None, back=210):
    v1 = (0, 0)
    vA0 = slib.A_for_class(c1, v1, back=back)
    p0 = slib.phi(vA0)
    As = [('A', slib.A_at(p0 + k * g)) for k in range(K - 1, -1, -1)]
    chars = [('Ebar', v1)]
    v = v1
    ds = ds or [21] * len(Ls)
    for L, d in zip(Ls, ds):
        W = slib.pair_vectors(L, L)
        if d not in W:
            raise ValueError('no (d, L) = (%d, %d)' % (d, L))
        w = W[d][0]
        v = st.canon("Ebar", (v[0] + w[0], v[1] + w[1]))
        chars.append(('Ebar', v))
    return As + chars


def classify(out, f):
    """Split identify() output at the end into right-movers, left-movers
    and stayers, by family speed."""
    data, left, stay = [], [], []
    for n, v, ab in out:
        if v is None or n not in LIB:
            stay.append(n)
            continue
        u = slib.vel(n)
        if u > 0.3:
            data.append((n, v))
        elif u < -0.3:
            left.append((n, v))
        else:
            stay.append((n, v))
    return data, left, stay


def run(g, c1, K, Ls, ds=None, extra=600):
    items = tape_items(g, c1, K, Ls, ds)
    t0 = max(v[0] for n, v in items)
    span = st.core_at(*items[-1], t0)[1] - st.core_at(*items[0], t0)[0]
    T = int(span / 0.9) + extra
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    f.run(T)
    out = f.identify()
    return f, out, items


def summary(out, items):
    data, left, stay = classify(out, None)
    vlast = items[-1][1]
    # state of each datum against the last char's *original* phase is not
    # meaningful once chars move; report data phases relative to the first
    # leader, and stayers by name and L against char 1.
    p0 = slib.phi(items[0][1])
    ds = ['%s%+d' % (n, slib.phi(v) - p0) if n == 'A' else n for n, v in data]
    st_ = []
    for x in stay:
        if isinstance(x, tuple):
            n, v = x
            if abs(slib.vel(n) + 4 / 15) < 1e-9:
                st_.append('%s:%d' % (n, slib.Lsep(v)))
            else:
                st_.append('%s' % n)
        else:
            st_.append(x)
    return len([1 for n, v in data if n == 'A']), ds, [n for n, v in left], st_


if __name__ == '__main__':
    if sys.argv[1] == 'sweep':
        g, c1, K, L0, ns = map(int, sys.argv[2:7])
        Lfar = int(sys.argv[7]) if len(sys.argv) > 7 else None
        for n in range(ns):
            Ls = [L0 + 42 * n] + ([Lfar] if Lfar else [])
            try:
                f, out, items = run(g, c1, K, Ls)
            except ValueError as e:
                print('n=%d L=%d  %s' % (n, Ls[0], e))
                continue
            nd, ds, left, stay = summary(out, items)
            print('n=%2d L2=%5d  data=%2d  left=%-30s stay=%s' % (n, Ls[0], nd, ' '.join(left), ' '.join(stay)))
            print('        data phases:', ' '.join(ds))
    else:
        g, c1, K = map(int, sys.argv[1:4])
        Ls = [int(z) for z in sys.argv[4].split(',')]
        ds = [int(z) for z in sys.argv[5].split(',')] if len(sys.argv) > 5 else None
        f, out, items = run(g, c1, K, Ls, ds)
        nd, ds_, left, stay = summary(out, items)
        print('data=%d  left=%s  stay=%s' % (nd, ' '.join(left), ' '.join(stay)))
        print('data phases:', ' '.join(ds_))
