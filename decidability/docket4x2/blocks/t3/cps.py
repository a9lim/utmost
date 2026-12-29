import sys
from vmodel import vbounce
def strip(s):
    a=0
    while s[2*a:2*a+2]=='21': a+=1
    b=0
    while len(s)-2*b-2>=2*a and s[len(s)-2*b-2:len(s)-2*b]=='21': b+=1
    return a, s[2*a:len(s)-2*b], b
def run(V,h,maxb=3000):
    k=0
    while k<maxb:
        s=''.join(map(str,V)); s2=s[:h]+'|'+s[h:]
        a,mid,b=strip(s)
        # place head marker in mid
        hm=h-2*a
        mids=mid[:hm]+'|'+mid[hm:] if 0<=hm<=len(mid) else mid+('  h@%d'%hm)
        print(str(k).rjust(3), str(a).rjust(3), mids.rjust(40), str(b).rjust(3))
        r=vbounce(V,h)
        if r is None: print('halt'); break
        V,h=r; k+=1
if __name__=='__main__':
    V=[int(c) for c in sys.argv[1]]; h=int(sys.argv[2]); run(V,h)
