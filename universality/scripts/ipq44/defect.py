"""A fixed point's window with one read flipped: how many reads of the
following windows differ from the background pattern (best of its phases),
and where.  A glider would keep a bounded number of differences."""
import sys
from sim import parse
from window import realize, turn
prog = parse(sys.argv[1]); n = int(sys.argv[2]); pat = sys.argv[3]
N = len(prog); phi = 0
p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
base = [int(pat[i % len(pat)]) for i in range(p)]
def mism(w):
    best = None
    for s in range(len(pat)):
        d = [i for i in range(len(w)) if w[i] != int(pat[(i + s) % len(pat)])]
        if best is None or len(d) < len(best):
            best = d
    return best
# check background is a fixed point
q = realize(prog, phi, n, base)
_, _, n1, w1 = turn(prog, phi, q, n)
print('background next window mismatches', len(mism(w1)), 'n ->', n1)
for j in map(int, sys.argv[4].split(',')):
    w = list(base); w[j] ^= 1
    q = realize(prog, phi, n, w); ph = phi; m = n
    out = []
    for i in range(4):
        ph2, q, m2, w2 = turn(prog, ph, q, m)
        d = mism(w2)
        out.append('%d@%s' % (len(d), (d[0], d[-1]) if d else '-'))
        ph, m = ph2, m2
        if m == 0: break
    print('flip', j, 'of', p, ':', '  '.join(out))
