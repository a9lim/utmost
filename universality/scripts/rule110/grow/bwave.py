"""One B-family glider entering a unary tape from the right, exact CA:
what comes out (data going right, what reaches the left end) and which
chars survive.  The tape: Ebars at d = 21, separations n (L = 273 + 42 n).

python3 bwave.py name n1,n2,... T [phase-steps]
"""
import sys
import glib
import slib
import st
from st import LIB


def items_for(name, ns, k=0):
    chars = [('Ebar', (0, 0))]
    v = (0, 0)
    for n in ns:
        w = glib.pair_vector(21, 273 + 42 * n)
        v = st.canon('Ebar', (v[0] + w[0], v[1] + w[1]))
        chars.append(('Ebar', v))
    t0 = max(vv[0] for nn, vv in chars)
    last = chars[-1][1]
    a, b = st.core_at('Ebar', last, t0)
    G = LIB[name]
    # a B-family instance right of the last char, ether consistent, k-th option
    found = []
    for vt in range(G.p):
        for vx in range(b + 30, b + 30 + 60):
            if (vx + 4 * vt - (st.left_phase('Ebar', last) + 7)) % 14:
                continue
            aa, bb = st.core_at(name, (vt, vx), t0)
            if aa >= b + 30:
                found.append((st.klass('Ebar', last, name, (vt, vx)), (vt, vx)))
    seen, opts = set(), []
    for c, v in found:
        if c not in seen:
            seen.add(c)
            opts.append(v)
    return chars + [(name, opts[k % len(opts)])], t0, len(opts)


if __name__ == '__main__':
    name = sys.argv[1]
    ns = [int(z) for z in sys.argv[2].split(',')]
    T = int(sys.argv[3])
    for k in range(int(sys.argv[4]) if len(sys.argv) > 4 else 1):
        items, t0, nopt = items_for(name, ns, k)
        f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
        f.run(T)
        out = f.identify()
        print('class option %d/%d:' % (k, nopt), ' '.join('%s@%d' % (n, ab[0]) for n, v, ab in out))
