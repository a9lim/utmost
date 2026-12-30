import sys, itertools
from collections import Counter
from exc import setup, s
import region
m0, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
m, T, closed, qin = setup(m0, side)
res=Counter(); bad=[]
for L in range(n+1):
    for bits in itertools.product((0,1), repeat=L):
        if bits and bits[-1]==0: continue
        for q in qin:
            r = region.excursion(T, q, bits, 20000, L+40, closed)
            res[r[0]]+=1
            if r[0] in ('far','long') and len(bad)<5: bad.append(('ABCD'[q], s(bits), r[0], r[3]))
print(m0, dict(res)); [print('  ',b) for b in bad]
