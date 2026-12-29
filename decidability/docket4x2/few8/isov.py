import itertools,sys
from collections import Counter
from wall2 import go
from isodepth import first_pass
def tape(gs):
    s=[1]
    for g in reversed(gs): s+= [0]*g+[1]
    return s
def gl(near):
    ones=[i for i,c in enumerate(near) if c=='1']
    return tuple(ones[i+1]-ones[i]-1 for i in range(len(ones)-1))
n=int(sys.argv[1]); G=int(sys.argv[2])
C=Counter(); ex={}
for m in range(1,n+1):
    for gs in itertools.product(range(1,G+1),repeat=m):
        gs=(1,)+gs
        if gs[1]%2==0: continue
        f=first_pass(tape(list(gs)))
        if f[0]!='V': continue
        r=go(tape(list(gs)))
        key=(gl(f[2])[:7], r[0])
        C[key]+=1; ex.setdefault(key,gs)
for k,v in C.most_common(): print(v,k,ex[k])
