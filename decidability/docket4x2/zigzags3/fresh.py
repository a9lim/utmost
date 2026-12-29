"""At clean states (R = 0 1) after the first growth, print the fresh region (from the least
turn cell so far to the slot), runs of 001 compressed."""
from t22 import *
import sys, re
from collections import Counter
rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
def comp(t):
    t=re.sub(r'(\.\.1){2,}', lambda mo:'(..1)*', t)
    t=re.sub(r'(\.1\.){2,}', lambda mo:'(.1.)*', t)
    return t
shapes=Counter()
for i in range(N):
    L,R=rand_phase(n,rng)
    b=split(L)
    if b is None: continue
    tail=L[b:]; w,h=absw(L,R,b); m=None; c=0
    while c<5000:
        mm=cycle(L,R)
        if mm[0]=='halt': break
        L2,R2=mm[1],mm[2]; bb=split(L2)
        if bb is None or len(L2)-bb!=len(tail): break
        w2,h2=absw(L2,R2,bb)
        p=next(i for i in range(max(len(w),len(w2))) if (w[i] if i<len(w) else 0)!=(w2[i] if i<len(w2) else 0))
        m=p if m is None else min(m,p)
        if trim(R2)==[0,1]:
            shapes[comp(s(w2[m:h2]))]+=1
        L,R,w,h=L2,R2,w2,h2; c+=1
print(len(shapes))
for k,v in shapes.most_common(60): print(v,k)
