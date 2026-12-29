import sys, itertools
from vis import *
N=int(sys.argv[1]); best=[]
cnt=collections.Counter()
for bits in itertools.product('01',repeat=N):
    w='110'+''.join(bits)
    if w.endswith('0'): continue
    c=chain(w)
    cnt[(len(c),c[-1])]+=1
    if len(c)>len(best): best=c
print(sorted(cnt.items()))
for x in best: print(x)
