# T17 = 1LA0LB_0LC---_0RA1RD_1LD0RC ; raw simulator with canonical points.
# states A=0 B=1 C=2 D=3
T = {(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(0,-1,2),(1,1):None,
     (2,0):(0,1,0),(2,1):(1,1,3),(3,0):(1,-1,3),(3,1):(0,1,2)}
def run(t, pos, q, fuel=10**6, show=False):
    t=dict(t); lo=min(t) if t else 0; hi=max(t) if t else 0
    lo=min(lo,pos); hi=max(hi,pos); lo0,hi0=lo,hi
    hist=[]; cans=[]
    for step in range(fuel):
        s=t.get(pos,0)
        # canonical: C on 1 at pos, previous 8 steps were the turn A(1),B(0),C(1),D(0),D(1),C(1),D(0),D(1)
        if q==2 and s==1 and len(hist)>=8 and hist[-8][0]==0 and hist[-8][2]==1 and hist[-7][0]==1 and hist[-7][2]==0 and hist[-6][0]==2 and hist[-6][2]==1:
            cans.append((step,pos,dict(t),hi))
        a=T[(q,s)]
        if a is None: return 'halt',step,cans,lo,hi,lo0,hi0,t
        hist.append((q,pos,s)); w,d,q2=a; t[pos]=w; pos+=d; q=q2
        lo=min(lo,pos); hi=max(hi,pos)
    return 'fuel',fuel,cans,lo,hi,lo0,hi0,t
def word(t,a,b): return ''.join(str(t.get(i,0)) for i in range(a,b+1))
def runs_of(t,p,hi):
    w=word(t,p,hi).rstrip('0')
    return [len(x) for x in w.split('0')] if w else []
