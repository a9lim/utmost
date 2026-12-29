# search for Q = L + sum a_j f_j (a_j >= 0) non-increasing over rounds of M2 visits
import itertools, sys, numpy as np
from scipy.optimize import linprog
def rounds(q,w):
    t=list(w)+[0]*4
    def get(i):
        while i>=len(t): t.append(0)
        return t[i]
    def setc(i,v):
        while i>=len(t): t.append(0)
        t[i]=v
    def last1():
        for k in range(len(t)-1,-1,-1):
            if t[k]: return k
        return -1
    snaps=[list(t)]
    pos=0; s=q
    while True:
        start=pos
        while True:
            if pos>last1(): return snaps,'E'
            c=get(pos)
            if s=='B' and c==0: s='C'; pos+=1; continue
            if s=='C' and c==0: setc(pos,1); s='B'; pos+=1; continue
            if s=='C' and c==1:
                if pos==start and start==0: setc(0,0); snaps.append(list(t)); return snaps,'C'
                setc(pos-1,1); setc(pos,0); pos+=1; continue
            if s=='B' and c==1:
                nx=get(pos+1)
                if pos==start:
                    if nx==0: setc(pos+1,1); snaps.append(list(t)); return snaps,'B'
                    setc(pos+1,0); setc(pos,0); dpos=pos-1
                else:
                    setc(pos-1,0); setc(pos,0); setc(pos+1,1-nx); dpos=pos-2
                break
        while True:
            if dpos<0: snaps.append(list(t)); return snaps,'D'
            c=get(dpos)
            if c==1: setc(dpos,0); dpos-=1; continue
            setc(dpos,1)
            if dpos-1<0: snaps.append(list(t)); return snaps,'A'
            if dpos-2<0: snaps.append(list(t)); return snaps,'B'
            if get(dpos-2)==1:
                setc(dpos-2,0); setc(dpos-1,0); dpos=dpos-3; continue
            else:
                setc(dpos-2,1); setc(dpos-1,1); setc(dpos,0)
                snaps.append(list(t))
                pos=dpos+1; s='C'; break
K=int(sys.argv[2]) if len(sys.argv)>2 else 3
pats=[p for k in range(1,K+1) for p in itertools.product((0,1),repeat=k)]
def feats(t):
    L=max([i for i,c in enumerate(t) if c],default=-1)
    u=list(t[:L+1])
    # count pattern occurrences fully inside 0..L
    f=[]
    for p in pats:
        k=len(p); f.append(sum(1 for i in range(len(u)-k+1) if tuple(u[i:i+k])==p))
    return L,f
N=int(sys.argv[1])
rows=set()
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            sn,r=rounds(q,w)
            # include escapes? only consider pairs of snapshots
            for a,b in zip(sn,sn[1:]):
                La,fa=feats(a); Lb,fb=feats(b)
                rows.add((Lb-La,)+tuple(y-x for x,y in zip(fa,fb)))
rows=list(rows)
print(len(rows),'distinct deltas; patterns',len(pats))
A=np.array([r[1:] for r in rows],dtype=float); b=-np.array([r[0] for r in rows],dtype=float)
# A a <= b  i.e. dL + A a <= 0
res=linprog(c=np.ones(len(pats)),A_ub=A,b_ub=b,bounds=[(0,None)]*len(pats),method='highs')
print(res.status,res.message)
if res.status==0:
    for p,a in zip(pats,res.x):
        if a>1e-9: print(''.join(map(str,p)),round(a,4))
