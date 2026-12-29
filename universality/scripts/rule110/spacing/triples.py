"""Three Ebars at near-field gaps, crossed by one A at every class: exact
CA against the clean model.  Each gap runs over its d's stable spacings
up to Lmax.  Only stable triples are run.

python3 triples.py Lmax > out_triples.txt
"""
import sys
import slib
import pairs
import st

if __name__ == '__main__':
    Lmax = int(sys.argv[1])
    W = slib.pair_vectors(0, Lmax)
    gaps = []
    for d in sorted(W):
        for w in W[d]:
            if pairs.stable_pair((0, 0), w) is True:
                gaps.append((d, w))
    print('# %d stable pair gaps up to L=%d' % (len(gaps), Lmax))
    counts = {}
    for d1, w1 in gaps:
        for d2, w2 in gaps:
            v1 = (0, 0)
            v2 = st.canon('Ebar', w1)
            v3 = st.canon('Ebar', (v2[0] + w2[0], v2[1] + w2[1]))
            ok = slib.stable_together([('Ebar', v1), ('Ebar', v2), ('Ebar', v3)])
            if not ok:
                print('%2d %4d %2d %4d  -  not-a-triple' % (d1, slib.Lsep(w1), d2, slib.Lsep(w2)))
                counts['not-a-triple'] = counts.get('not-a-triple', 0) + 1
                continue
            for c in (10, 24, 38, 52, 66, 80):
                vA = slib.A_for_class(c, v1)
                items = [('A', vA), ('Ebar', v1), ('Ebar', v2), ('Ebar', v3)]
                f, out = slib.exact(items)
                lab, pred, ev = slib.label(items, f)
                counts[lab] = counts.get(lab, 0) + 1
                if lab != 'same':
                    print('%2d %4d %2d %4d %2d  %-12s %s   [clean: %s]' % (
                        d1, slib.Lsep(w1), d2, slib.Lsep(w2), c, lab,
                        pairs.fmt([(n, v) for n, v, ab in out], vA, v1), pairs.fmt(pred, vA, v1)), flush=True)
    print('# counts', counts)
