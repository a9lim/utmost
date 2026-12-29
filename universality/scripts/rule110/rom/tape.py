"""Items 1-3 in the exact CA: one B-family packet entering a static Ebar
tape from the right.

The tape: Ebars c1..cK left to right, consecutive separations given as
(L, d) pairs (L in 15ths of a cell, d = phi mod 84; glib.pair_vector).  The
seed packet sits right of cK in collision class option k.  After the run,
every Ebar left is matched to its input in order (when the count agrees)
and its displacement (dL, dphi) printed, with every other product.

python3 tape.py SEED 'L1:d1,L2:d2,...' T [k]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib                    # noqa: E402
import st                      # noqa: E402
import slib                    # noqa: E402
import glib                    # noqa: E402
from rlib import LIB, phi, Lval   # noqa: E402

SEEDS = {'B': [('B', (0, 0))], 'Bw10': [('Bw10', (0, 0))],
         'P': [('B', (0, 0)), ('Bbar', (0, 22))]}


def build(seed, seps, k=0, gap=40):
    chars = [('Ebar', (0, 0))]
    v = (0, 0)
    for L, d in seps:
        w = glib.pair_vector(d, L)
        if w is None:
            raise ValueError('no (d, L) = (%d, %d)' % (d, L))
        v = st.canon('Ebar', (v[0] + w[0], v[1] + w[1]))
        chars.append(('Ebar', v))
    pk = SEEDS[seed]
    last = chars[-1][1]
    # translate the packet so that it is right of the last char, ether
    # consistent, in class option k (classes of the packet vs Ebar)
    P = rlib.common_period([n for n, vv in pk])
    basis = st.hnf([(30, -8), P])
    t0 = max(vv[0] for n, vv in chars) + 30
    a, b = st.core_at('Ebar', last, t0)
    opts = {}
    for tt in range(P[0]):
        for xx in range(b - 400, b + 400):
            v0 = (pk[0][1][0] + tt, pk[0][1][1] + xx)
            if (st.left_phase(pk[0][0], v0) - st.left_phase('Ebar', last) - 7) % 14:
                continue
            aa, bb = st.core_at(pk[0][0], v0, t0)
            if aa < b + gap or aa > b + gap + 60:
                continue
            c = st.reduce((v0[0] - last[0], v0[1] - last[1]), basis)
            if c not in opts or aa < opts[c][0]:
                opts[c] = (aa, (tt, xx))
    cls = sorted(opts)
    c = cls[k % len(cls)]
    tt, xx = opts[c][1]
    items = chars + [(n, (vv[0] + tt, vv[1] + xx)) for n, vv in pk]
    return items, t0, c, len(cls)


def report(items, out, quiet=False):
    chars = [v for n, v in items if n == 'Ebar']
    eb = [v for n, v, ab in out if n == 'Ebar']
    lines = []
    if len(eb) == len(chars):
        ds = []
        for v0, v1 in zip(chars, eb):
            d = (v1[0] - v0[0], v1[1] - v0[1])
            ds.append('%d/%d' % (Lval(d), phi(d) % 84))
        lines.append('all %d chars kept; displacement L/phi: %s' % (len(chars), ' '.join(ds)))
    else:
        lines.append('chars in %d, Ebars out %d' % (len(chars), len(eb)))
    lines.append('products: ' + ' '.join(n for n, v, ab in out))
    return len(eb) == len(chars), lines


def run(seed, seps, T, k=0):
    items, t0, c, ncls = build(seed, seps, k)
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    f.run(T)
    out = f.identify()
    return items, out, c, ncls


if __name__ == '__main__':
    seed = sys.argv[1]
    seps = [tuple(int(z) for z in p.split(':')) for p in sys.argv[2].split(',')] if sys.argv[2] != '-' else []
    T = int(sys.argv[3])
    ks = [int(sys.argv[4])] if len(sys.argv) > 4 else range(6)
    done = set()
    for k in ks:
        items, out, c, ncls = run(seed, seps, T, k)
        if c in done:
            continue
        done.add(c)
        ok, lines = report(items, out)
        print('seed %s class %s (%d options):' % (seed, c, ncls))
        for ln in lines:
            print('   ' + ln)
