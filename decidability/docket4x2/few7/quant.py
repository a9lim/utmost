import random, sys, itertools
from collections import Counter
from hcell import runfull
OFF=200
def stats(tape,p,M):
    ones=[i for i in range(p,len(tape)) if tape[i]]
    onesP=[i for i in ones if i<=M]
    gaps=[ones[i+1]-ones[i]-1 for i in range(len(ones)-1)]
    gapsP=[onesP[i+1]-onesP[i]-1 for i in range(len(onesP)-1)]
    return dict(n1=len(ones), n1P=len(onesP), lenP=M-p, odd=sum(1 for g in gapsP if g%2), n3=gapsP.count(3), n2=gapsP.count(2))
random.seed(3)
C={}
for trial in range(int(sys.argv[1])):
    w=[random.randint(0,1) for _ in range(int(sys.argv[2]))]
    s,r=runfull(w)
    M=-10**9; prev=None
    for k in range(len(s)):
        reach,tape,p=s[k]
        if k>0: M=max(M,reach+OFF)
        st=stats(tape,p,M if k>0 else p+4)
        if prev is not None and k>=2:
            for key in st:
                d=st[key]-prev[key]
                C.setdefault(key,Counter())[(d>0)-(d<0)]+=1
        prev=st
for key in C: print(key, dict(C[key]))
print('---')
random.seed(3)
D=Counter(); ex=[]
for trial in range(int(sys.argv[1])):
    w=[random.randint(0,1) for _ in range(int(sys.argv[2]))]
    s,r=runfull(w)
    M=-10**9; seq=[]
    for k in range(len(s)):
        reach,tape,p=s[k]
        if k>0: M=max(M,reach+OFF)
        else: continue
        st=stats(tape,p,M)
        seq.append((st['lenP'],st['n1P'],2*st['lenP']-7*st['n1P'], p-OFF, M-OFF))
    for a,b in zip(seq,seq[1:]):
        D[(b[2]-a[2])]+=1
    if len(seq)>=4 and len(ex)<6: ex.append(seq)
print(sorted(D.items()))
for e in ex: print(e)
