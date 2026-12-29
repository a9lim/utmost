"""Write detsearch batteries for the Rust core: quiet rows (W walls with
ether, gliders and junk behind; small ones first) and hit rows (one A, D1
or D2, or an A group, reaching a W wall).  detdump.py out.txt [nquiet]"""
import sys, random
import detsearch as D
from lib import compose, SPEC
out, nq = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 40
rows = []
tiny = []
for q in D.ETH_PH_ONE:
    for N in (28, 42):
        w = compose([('ether', q, N), ('wall', q, 0)]).lstrip('0')
        if D.quiet_ok(w, 12): tiny.append((w, 12))
small = [(w, 30) for w in D.make_quiet(16, 30, 1) if len(w) < 150]
big = [(w, 60) for w in D.make_quiet(3 * nq, 60, 2) if len(w) < 260][:nq]
hits = []
for nm in D.MOVERS_RIGHT:
    for j in range(SPEC[nm][0]):
        for gap in (0, 5, 10):
            row = compose([('ether', 0, 56), ('g', nm, j, 0), ('wall', 3, 2 + gap)]).lstrip('0')
            t = D.deviation6(row, 300)
            if t is not None and t > 20:
                hits.append((nm, j, gap, row, t))
for k in (2, 3, 4):
    for j in range(3):
        for g in (0, 2):
            row = compose([('ether', 0, 56)] + [('g', 'A', j, g)] * k + [('wall', 3, 10)]).lstrip('0')
            t = D.deviation6(row, 300)
            if t is not None and t > 20:
                hits.append(('A%d' % k, j, g, row, t))
with open(out, 'w') as f:
    for w, R in tiny + small + big: f.write('Q %d %s\n' % (R, w))
    for nm, j, gap, row, t in hits: f.write('H %s %d %d %d %s\n' % (nm, j, gap, t, row))
print('quiet', len(tiny), len(small), len(big), 'hits', len(hits), sorted(set(h[0] for h in hits)),
      'max tdev', max(h[4] for h in hits))
