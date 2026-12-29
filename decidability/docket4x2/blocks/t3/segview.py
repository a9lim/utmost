import sys, random
from vmodel import vbounce, to_v
def segs(V,h):
    out=''; i=0; n=None
    for idx,x in enumerate(V):
        if idx==h: 
            if n is not None: out+=sym(n); n=None
            out+='^'
            # a leading 1 after the head continues the previous segment: mark
        if x==2:
            if n is not None: out+=sym(n)
            n=0
        elif x==1:
            if n is None: out+='+'   # 1 not after a 2 (after a wall or head)
            else: n+=1
        else:
            if n is not None: out+=sym(n); n=None
            out+='w'
    if n is not None: out+=sym(n)
    return out
def sym(n): return '.' if n==1 else str(n)
def run(V,h,maxb=200):
    k=0
    while k<maxb:
        print(str(k).rjust(3), segs(V,h))
        r=vbounce(V,h)
        if r is None: print('halt'); return
        V,h=r; k+=1
if __name__=='__main__':
    V=[int(c) for c in sys.argv[1]]; h=int(sys.argv[2]); run(V,h)
