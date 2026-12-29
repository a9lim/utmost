import sys, random
from t13 import *
def doms(m, lo, hi):
    # domain lengths of t over [lo,hi], and index of head's domain + offset
    t=[m.t.get(i,0)^(i%2) for i in range(lo,hi+1)]
    out=[]; cur=1; hd=None
    for i in range(1,len(t)):
        if t[i]==t[i-1]: cur+=1
        else: out.append(cur); cur=1
        if lo+i==m.p: hd=(len(out),cur-1)
    out.append(cur)
    if m.p==lo: hd=(0,0)
    return out, hd, t[0]
def hull(m):
    ks=[k for k,v in m.t.items() if v]+[m.p]
    return min(ks), max(ks)
def turns(m, maxsteps):
    prev=None; ev=[]
    while m.steps<maxsteps:
        if inN(m): return ev,'N'
        q=m.q; h=m.t.get(m.p,0); a=T[(q,h)]
        if a is None: return ev,'halt'
        # right sweep D0/B1 = moving right; left sweep B0/C1 moving left
        if (q,h)==(1,0) and prev in ((3,0),): ev.append(('R',m.steps,snap(m)))
        if (q,h)==(3,0) and prev in ((2,0),(1,1)) : pass
        if (q,h) in ((2,0),): ev.append(('C0',m.steps,snap(m)))
        prev=(q,h); m.step()
    return ev,'fuel'
def snap(m):
    lo,hi=hull(m); lo-=2; hi+=2
    d,hd,t0=doms(m,lo,hi)
    return d,hd
if __name__=='__main__':
    random.seed(int(sys.argv[1]))
    g=[random.randint(0,1) for _ in range(int(sys.argv[2]))]
    k=int(sys.argv[3])
    t={}
    for i in range(2*k): t[i]=(i+1)%2
    for i,c in enumerate(g): t[2*k+i]=c
    m=M(3,t,-1)
    ev,res=turns(m,10**6)
    for e in ev[:int(sys.argv[4])]:
        d,hd=e[2]
        s=' '.join(('*' if i==hd[0] else '')+str(x) for i,x in enumerate(d))
        print(f'{e[0]:2s} {e[1]:6d}  {s}')
    print(res, m.steps)
