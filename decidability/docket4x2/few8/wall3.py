import random,sys
from collections import Counter
from wall2 import go
def iso(n):
    s=[]
    while len(s)<n:
        if s and s[-1]==1: s.append(0)
        else: s.append(1 if random.random()<float(sys.argv[4]) else 0)
    return s
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3])
C=Counter(); ex={}
for _ in range(N):
    T=iso(random.randint(0,L))
    if T and T[-1]==1: T.append(0)
    T+= [0,1,0,1] if random.random()<0.5 else [0,1]
    if any(T[i]==1 and T[i+1]==1 for i in range(len(T)-1)): continue
    r=go(T,PAD=2*L+200,maxsteps=4*10**6); C[r]+=1
    if r[0] not in ('wall','G','R','H'): ex.setdefault(r,''.join(map(str,T)))
print(C); print(ex)
