"""Sanity check for detsearch's batteries: the halt lane's (8, 3) shape,
R110F + a return chain E F G H that halts on the old 5-suffix 00001 (six
1s at the wall a step earlier).  It should never halt on a quiet row and
should halt on D hits."""
import detsearch as D
L = {c: i for i, c in enumerate('ABCDEFGH')}
def parse(spec, n=3):
    t = []
    for part in spec.split('_'):
        for k in range(n):
            a = part[3 * k:3 * k + 3]
            t.append(None if a == '...' else 'H' if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, L[a[2]]))
    return t
# A: R110F pass; B at blank -> E; C at blank -> D (as R110F)
M83 = ('...1RA2RB_2LE2RA2RC_2LD2RA1RC_0RA1LD2LD_'
       '...---2LF_...1LG2LD_...1LH2LD_...---2LD_...---...___')
spec = M83.rstrip('_')
t = parse(spec)
t += [None] * (8 * 3 - len(t))
S = D.Search(8, 3, [0, 0, 1], [], 60)
bat = D.battery(24)
halts = 0
for w, R in bat:
    res, x, _ = S.run(t, w, R, D.rows_of(w, R), None, True)
    if res != 'done': print('quiet', res, x)
for nm, j, gap, row, tdev in D.hits_small():
    R2 = tdev + 40
    res, x, _ = S.run(t, row, R2, D.rows_of(row, R2), None, True)
    print(nm, j, gap, tdev, res, x)
