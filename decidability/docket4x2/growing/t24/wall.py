# C-walk: record each C position < s (in the wall region) with the tape window [s-10, s+2]
import sys, random
from collections import Counter
from cwalk import isvis
def walkall(S,x,maxsteps=10**6):
    S=set(S); t=0; out=[]
    while t<maxsteps:
        t+=1
        out.append((x, frozenset(S)))
        if t>1 and isvis(S,x): return 'V',out
        if x not in S:
            if not any(p>=x for p in S): return 'Crun',out
            if x+1 in S: S.discard(x+1); x=x+1
            else: S.add(x); x=x+2
        else:
            S.discard(x)
            left=[p for p in S if p<x]
            if not left: return 'Ccarry',out
            y=max(left)
            if y==x-1: return 'H',out
            S.discard(y); S.add(y+1)
            if y-1 in S: S.discard(y-1); x=y
            else: x=y-2
    return 'T',out
if __name__=='__main__':
    U='00010'; k=3; s=5*k
    random.seed(int(sys.argv[1])); n=int(sys.argv[2])
    c=Counter()
    for trial in range(n):
        R='0'+''.join(random.choice('01') for _ in range(random.randint(1,20)))+'1'
        w=U*k+R
        S={i for i,ch in enumerate(w) if ch=='1'}
        e,out=walkall(S,0)
        prev=None
        seq=[]
        for x,S2 in out[1:]:
            if x<s and x>=s-10:
                win=''.join(('[%d]' % (i in S2)) if i==x else str(int(i in S2)) for i in range(s-10,s+3))
                seq.append(win)
        for wv in seq: c[wv]+=1
    for k2,v in c.most_common(40): print(v,k2)
