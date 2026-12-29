"""Score detector candidates: mis-simulations over every wall context (N
cells behind 56 ether cells, H rounds, and bare), outcomes on the hit
battery, and fresh quiet rows.  dcheck2.py m n vals N H spec..."""
import sys
from collections import Counter
import detsearch as D
from lib import compose
m, n, vals, N, H = int(sys.argv[1]), int(sys.argv[2]), [int(c) for c in sys.argv[3]], int(sys.argv[4]), int(sys.argv[5])
Lb = {c: i for i, c in enumerate('ABCDEFGH')}
def parse(spec):
    t = []
    for part in spec.split('_'):
        for k in range(n):
            a = part[3 * k:3 * k + 3]
            t.append(None if a == '...' else 'H' if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, Lb[a[2]]))
    return t
S = D.Search(m, n, vals, [], 60)
eth = compose([('ether', 0, 70), ('wall', 3, 0)])[:56]
hits = D.hits_small()
qs = D.make_quiet(60, 120, seed=11)
for spec in sys.argv[6:]:
    t = parse(spec)
    out = []
    for pre in ('', eth):
        c = Counter()
        for x in range(1 << (N - 1)):
            row = (pre + format(x * 2 + 1, '0%db' % N)).lstrip('0')
            res, _, _ = S.run(t, row, H, D.rows_of(row, H + 2), None, True)
            c[res] += 1
        out.append(dict(c))
    hc = Counter()
    for nm, j, gap, row, tdev in hits:
        res, _, _ = S.run(t, row, tdev + 60, D.rows_of(row, tdev + 60), None, True)
        hc[(nm[0], res)] += 1
    qc = Counter(S.run(t, w, 120, D.rows_of(w, 120), None, True)[0] for w in qs)
    print(spec)
    print('   contexts bare', out[0], 'behind ether', out[1])
    print('   hits', dict(hc), 'quiet', dict(qc))
