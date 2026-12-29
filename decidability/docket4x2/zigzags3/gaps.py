"""Clean states as gap sequences from the barrier; run from a chosen clean state."""
from t22 import *
import sys
def gaps(w):
    g=[];z=0
    for v in w:
        if v: g.append(z); z=0
        else: z+=1
    return g, z
def rle(g):
    out=[];i=0
    while i<len(g):
        j=i
        while j<len(g) and g[j]==g[i]: j+=1
        out.append('%d^%d'%(g[i],j-i) if j-i>1 else str(g[i])); i=j
    return ' '.join(out)
def from_abs(wabs):
    """clean state from absolute word X (barrier excluded): L = rev(X) + [1,1], R=[0,1]"""
    return list(reversed(wabs))+[1,1], [0,1]
def parse(t): return [1 if ch=='1' else 0 for ch in t]
if __name__=='__main__':
    X=parse(sys.argv[1])
    L,R=from_abs(X)
    def cb(c,L,R):
        if trim(R)==[0,1]:
            b=split(L); w,h=absw(L,R,b)
            g,z=gaps(w[:h])
            print('%4d %-60s | %s'%(c,rle(g),s(w,h)))
    print(run_phase(L,R,cb=cb))
