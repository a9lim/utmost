# Over-approximate the tail [b, inf) after the first growth: tail starts as 110111, the head is outside (left).
# Each excursion: the head enters at b in any state that a right move can carry (A, C, D) and runs until it
# leaves left, halts, or runs past a step/length cap. Reports turns inside the tail (canonical points at p-2 >= b).
import sys
from collections import deque
T = {(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(0,-1,2),(1,1):None,
     (2,0):(0,1,0),(2,1):(1,1,3),(3,0):(1,-1,3),(3,1):(0,1,2)}
CAP=int(sys.argv[1]) if len(sys.argv)>1 else 24
STEPS=20000
def excursion(u,s):
    t=list(u)+[0]*(CAP+4); pos=0; q=s; hist=[]; turned=False
    for _ in range(STEPS):
        if pos<0: 
            w=''.join(map(str,t)).rstrip('0')
            return ('exit',q,w,turned)
        if pos>=CAP: return ('cap',None,None,turned)
        x=t[pos]
        if q==2 and x==1 and len(hist)>=8 and hist[-8][0]==0 and hist[-8][2]==1 and hist[-7][0]==1 and hist[-7][2]==0 and hist[-6][0]==2 and hist[-6][2]==1:
            if hist[-6][1]>=0: turned=True
        a=T[(q,x)]
        if a is None: return ('halt',None,None,turned)
        hist.append((q,pos,x)); w,d,q2=a; t[pos]=w; pos+=d; q=q2
    return ('steps',None,None,turned)
start='110111'
seen={start}; dq=deque([start]); stats={}
viol=[]
while dq:
    u=dq.popleft()
    for s in (0,2,3):
        k,qe,w,turned=excursion([int(c) for c in u],s)
        stats[k]=stats.get(k,0)+1
        if turned and k in ('exit','halt'): viol.append((u,s,k,w))
        if k=='exit' and w not in seen:
            seen.add(w); dq.append(w)
print('reachable tails',len(seen),'outcomes',stats,'violations',len(viol))
for v in viol[:10]: print(' viol',v)
bylen={}
for w in seen: bylen.setdefault(len(w),[]).append(w)
for L in sorted(bylen)[:12]: print(L,len(bylen[L]),sorted(bylen[L])[:12])
