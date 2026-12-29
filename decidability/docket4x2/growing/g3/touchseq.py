"""Absolute touch end of each visit along chains of #34 (cells, origin = original word start)."""
import sys, random, collections
from vis import *
from pairs import c00
def touched(w,w2):
    # w2 index j <-> w index j-2 ; rightmost w index that differs (w2 may extend right)
    n=max(len(w),len(w2)-2)+1
    d=-1
    for i in range(n):
        a=w[i] if i<len(w) else '0'
        j=i+2; b=w2[j] if j<len(w2) else '0'
        if a!=b: d=i
    return d
def tseq(w):
    out=[]; off=0
    while True:
        r=nextvisit(w)
        if r[0]!='V': out.append(r[0]); return out
        w2=r[1]
        out.append((touched(w,w2)-off, len(w)-1-off, c00(w2)-c00(w), runs(w)))
        off+=2; w=w2
if __name__=='__main__':
    random.seed(int(sys.argv[2])); worst=collections.Counter(); ex={}
    for t in range(int(sys.argv[3])):
        n=int(sys.argv[1])
        w='110'+''.join(random.choice(['1','1','10','110','11','0']) for _ in range(n)); w=w.rstrip('0')
        s=tseq(w)
        prev=None
        for e in s:
            if isinstance(e,str): break
            t,R,d00,rs=e
            if prev is not None:
                k=('d00<0' if d00<0 else 'd00=0', 'up' if t>prev[0] else ('same' if t==prev[0] else 'down'))
                worst[k]+=1
                if k not in ex: ex[k]=(prev,e)
            prev=e
    print(worst)
    for k,v in ex.items(): print(k,v)
