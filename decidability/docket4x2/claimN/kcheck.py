# K: if G(u)=(C,w) growth 1 and w=111u', then G(u') is not (C, growth 1).
# K': if G(u)=(C,w) growth 1, then G(w[1:]) returns with growth 0 or is closed.
import sys, itertools
from rec import Ret, norm
from collections import Counter
sys.setrecursionlimit(100000)
def G(v):
    t=norm('11'+v); r=Ret(t)
    if r[0]=='closed': return ('X',None,None)
    w=norm(r[1]); return (r[0], w, len(w)-len(t))
c=Counter(); ex={}
N=int(sys.argv[1])
for n in range(N+1):
    for R in itertools.product('01',repeat=n):
        u=''.join(R)
        if u and u[-1]=='0': continue
        s,w,g=G(u)
        if s!='C' or g!=1: continue
        x=w[1:]
        s2,w2,g2=G(x[2:]) if x.startswith('11') else (None,None,None)
        S,W,Gg=G(x[2:]) if False else (None,None,None)
        r=Ret(norm('1'+w))
        if r[0]=='closed': key=('relaunch closed',)
        else: key=('relaunch',r[0],len(norm(r[1]))-len(norm('1'+w)))
        key=key+(('inner',s2,g2) if s2 else ('x',x[:2]),)
        c[key]+=1; ex.setdefault(key,(u,w))
for k in sorted(c,key=str): print(k,c[k],ex[k])
