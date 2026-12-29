"""Two A's close in time (exact phi gap g, tightest first) against one
Ebar and against X-world pairs, every class of the first A: exact CA
against the clean model.  An A pair at gap g has, after one crossing,
entry state 35 - g at the next char (tag lane), so the far-gap behaviour
is the transducer's; what is asked here is where it stops being that.

python3 apairs.py gmax > out_apairs.txt
"""
import sys
import slib
import pairs
import st

if __name__ == '__main__':
    gmax = int(sys.argv[1])
    W = slib.pair_vectors(0, 1000)
    targets = [('single', [])]
    for d, L in ((21, 273), (21, 315), (21, 651), (35, 301), (35, 343), (35, 637)):
        w = [w for w in W[d] if slib.Lsep(w) == L][0]
        targets.append(('%d/%d' % (d, L), [w]))
    counts = {}
    for name, ws in targets:
        v1 = (0, 0)
        es = [('Ebar', v1)]
        v = v1
        for w in ws:
            v = st.canon('Ebar', (v[0] + w[0], v[1] + w[1]))
            es.append(('Ebar', v))
        for g in range(30, gmax + 1):
            for c in (10, 24, 38, 52, 66, 80):
                a1 = slib.A_for_class(c, v1)
                a2 = slib.A_at(slib.phi(a1) + g)
                items = [('A', a2), ('A', a1)] + es
                try:
                    f, out = slib.exact(items)
                except ValueError:
                    continue
                lab, pred, ev = slib.label(items, f)
                counts[(name, lab)] = counts.get((name, lab), 0) + 1
                if lab != 'same':
                    print('%-7s g=%3d (%5.1f cells) c=%2d  %-12s %s   [clean: %s]' % (
                        name, g, g / 3, c, lab, pairs.fmt([(n, v) for n, v, ab in out], a1, v1),
                        pairs.fmt(pred, a1, v1)), flush=True)
    for k in sorted(counts):
        print('# %-8s %-14s %d' % (k[0], k[1], counts[k]))
