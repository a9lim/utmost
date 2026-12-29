"""Find small gliders in ether by brute insertion: ES*k + w + ES*k.
For each w (length <= Lmax) run T steps on a window with ether far on both
sides; keep cases with exactly one defect after T steps that repeats
(same cells) after p steps shifted by d.  Prints one representative per
(width, period, displacement), shortest w first."""
import sys
from r110 import *
Lmax=int(sys.argv[1]) if len(sys.argv)>1 else 10
T=int(sys.argv[2]) if len(sys.argv)>2 else 90
K=30
found={}
for n in range(0,Lmax+1):
    for v in range(1<<n):
        w=format(v,'0%db'%n) if n else ''
        s=ES*K+w+ES*K; W=len(s); mask=(1<<W)-1
        x=from_str(s)
        hist=[]
        for t in range(T+60):
            x=step(x,mask)
            if t>=T: hist.append(x)
        st=to_str(hist[0],W)
        lo,hi=T+30,W-T-30
        d=defects(st,lo,hi)
        if len(d)!=1: continue
        a,b,pl,pr,wd=d[0]
        # find period: smallest p<=60 with defect pattern repeating shifted
        seg=st[a-14:b+14]
        res=None
        for p in range(1,60):
            sp=to_str(hist[p],W)
            dd=defects(sp,lo,hi)
            if len(dd)!=1: break
            a2,b2=dd[0][0],dd[0][1]
            if b2-a2==b-a and sp[a2-14:b2+14]==seg:
                res=(p,a2-a); break
        if res is None: continue
        key=(wd,)+res
        if key not in found:
            found[key]=w
            print('width',wd,'period',res,'w',repr(w),'defect cells',b-a,flush=True)
