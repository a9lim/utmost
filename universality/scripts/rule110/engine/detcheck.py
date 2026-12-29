"""Check a detector candidate: outcomes on every hit row (halt round vs the
hit's arrival at the 6-suffix), on the quiet battery, on fresh random W
rows, on long runs where the left front's A stream reaches the wall, and on
random rows.  detcheck.py m n vals spec   ('---' marks the halt entry)."""
import sys, random
import detsearch as D
from det83 import parse
from lib import compose, SPEC
m, n, vals, spec = int(sys.argv[1]), int(sys.argv[2]), [int(c) for c in sys.argv[3]], sys.argv[4]
L = {c: i for i, c in enumerate('ABCDEFGH')}
t = []
for part in spec.split('_'):
    for k in range(n):
        a = part[3 * k:3 * k + 3]
        t.append(None if a == '...' else 'H' if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, L[a[2]]))
S = D.Search(m, n, vals, [], 60)
def go(row, R):
    res, x, _ = S.run(t, row, R, D.rows_of(row, R), None, True)
    return res, x
from collections import Counter
# hits
out = Counter(); late = []
for nm, j, gap, row, tdev in D.hits_small():
    res, x = go(row, tdev + 60)
    out[(nm, res)] += 1
    if res == 'halt': late.append(x - tdev)
print('hits:', sorted(out.items()))
print('halt round minus 6-suffix deviation:', Counter(late))
# quiet: fresh random W rows, longer
qs = D.make_quiet(150, 150, seed=11)
print('fresh quiet rows', len(qs), Counter(go(w, 150)[0] for w in qs))
# A stream from fronts: ether rows with random left junk, long runs, until the wall has absorbed several A's
rng = random.Random(3); res_a = Counter(); hitsA = 0
for k in range(30):
    junk = ''.join(rng.choice('01') for _ in range(rng.randrange(0, 12)))
    row = ('1' + junk + compose([('ether', rng.randrange(14), 70), ('wall', 3, 0)])).lstrip('0')
    R = 700
    ws = D.wall_states(row, R, k=6)
    nd = sum(1 for tt in range(10, R + 1) if ws[tt] != ws[tt - 7])
    if nd: hitsA += 1
    res_a[go(row, R)[0]] += 1
print('ether rows with fronts, 700 rounds (%d of 30 see the wall hit):' % hitsA, res_a)
# random rows
res_r = Counter(go(''.join(['1'] + [rng.choice('01') for _ in range(rng.randrange(5, 60))] + ['1']), 300)[0] for _ in range(300))
print('random rows, 300 rounds:', res_r)
