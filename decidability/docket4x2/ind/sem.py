import sys
from vis import *
from surv import D as DF
spec, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa, R = DF[(spec, side)]; R = set(R); M = mach(spec, side)
def b_lsb_near(w): return sum(x << i for i, x in enumerate(w))
def b_msb_near(w): 
    v = 0
    for x in w: v = 2 * v + x
    return v
fib = [1, 2]
while len(fib) < 80: fib.append(fib[-1] + fib[-2])
def zeck0(w):  # complement digits: 0s as Zeckendorf ones, near end least significant
    return sum(fib[i] for i, x in enumerate(w) if x == 0)
for q in M[2]:
    print('state', S[q])
    for L in range(1, n + 1):
        for u in wordsR(L, dfa, R):
            r, w = visit(M, q, u)
            if not isinstance(r, int): continue
            s = ''.join(map(str, u)); t = ''.join(map(str, w))
            print('  %-12s -> %s %-14s  lsb %d->%d  msb %d->%d' % (s, S[r], t, b_lsb_near(u), b_lsb_near(w), b_msb_near(u), b_msb_near(w)))
