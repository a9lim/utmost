import itertools,sys
from collections import defaultdict
from wall2 import go
from isodepth import first_pass
def tape(gs):
    s=[1]
    for g in reversed(gs): s+= [0]*g+[1]
    return s
n=int(sys.argv[1]); G=int(sys.argv[2])
res=defaultdict(list)
for m in range(1,n+1):
    for gs in itertools.product(range(1,G+1),repeat=m):
        gs=(1,)+gs
        if gs[1]%2==0: continue
        r=go(tape(list(gs))); f=first_pass(tape(list(gs)))
        res[(f[0],r[0],r[1])].append(gs)
for k in sorted(res, key=lambda k:-len(res[k])):
    print(k, len(res[k]), res[k][:8])
