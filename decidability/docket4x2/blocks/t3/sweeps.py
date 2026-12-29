import sys, random
from vmodel import to_v, vbounce
def run(V,h,maxb=3000,show_all=False):
    k=0; out=[]
    while k<maxb:
        s=''.join(map(str,V))
        wall='0' in s[h:]
        if show_all or not wall: out.append((k, s[:h]+'|'+s[h:]))
        r=vbounce(V,h)
        if r is None: out.append((k,'halt')); break
        V,h=r; k+=1
    return out
if __name__=='__main__':
    V=[int(c) for c in sys.argv[1]]; h=int(sys.argv[2])
    for k,s in run(V,h,show_all=len(sys.argv)>3): print(k,s)
