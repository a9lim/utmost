from cwalk import *
from sim import run_visit
import random
from itertools import product
bad=0;n=0
for L in range(0,14):
    for ws in product('01',repeat=L):
        w='0001000'+''.join(ws)
        r=run_visit(w)
        S={i for i,c in enumerate(w) if c=='1'}
        e,S2,x,t=cwalk(S,0,visit=isvis)
        n+=1
        if r[0]=='V':
            nw=''.join('1' if (x+i) in S2 else '0' for i in range(0,max(S2)-x+1)).rstrip('0') if S2 else ''
            ok = (e=='V' and nw==r[1] and x==r[4])
        elif r[0]=='H': ok = e=='H'
        elif r[0]=='C': ok = e in ('C-run','C-carry')
        else: ok=False
        if not ok:
            bad+=1
            if bad<5: print(w,r[:2],r[4],e,x)
print(n,bad)
