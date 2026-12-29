import sys, itertools
from rec import Ret, norm
from collections import Counter
sys.setrecursionlimit(100000)
def G(v):
    t=norm('11'+v); r=Ret(t)
    if r[0]=='closed': return ('X',None,None)
    w=norm(r[1]); return (r[0], w, len(w)-len(t))
c=Counter(); ex={}
for n in range(int(sys.argv[1])+1):
    for R in itertools.product('01',repeat=n):
        z=''.join(R)
        if z and z[-1]=='0': continue
        s,w,g=G(z)
        if s!='B': continue
        s2,w2,g2=G(w)
        # relation of w2 to w
        key=(g, s2, g2)
        c[key]+=1; ex.setdefault(key,(z,w,w2))
for k in sorted(c,key=str): print(k,c[k],ex[k])
