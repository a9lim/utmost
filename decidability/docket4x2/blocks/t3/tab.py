import sys
from vmodel import vbounce
def height(V,h,maxb=5000):
    k=0
    while k<maxb:
        r=vbounce(V,h)
        if r is None: return k
        V,h=r; k+=1
        s=''.join(map(str,V))
        if h==1 and len(s)%2==0 and s=='21'*(len(s)//2): return ('c',k)
    return None
for X in sys.argv[1:]:
    print('X=',X)
    for a in range(0,7):
        row=[]
        for b in range(0,7):
            s='21'*a+X+'21'*b
            V=[int(c) for c in s]
            row.append(height(V,1))
        print(a, row)
