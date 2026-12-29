import sys, itertools, collections, random
from h1lib import tapeQ, until_lv, Qof, blocks, bl
from meas2 import z00, odd1
def Dstd(Q):
    Q=Q.rstrip('0'); b=blocks(Q); pos=0
    for (z,o) in b:
        if (z,o) not in ((2,2),(1,4)): return len(Q)-pos
        pos+=z+o
    return 0
def mu(Q): return (z00(Q.rstrip('0')),odd1(Q),Dstd(Q))
def check(Qs):
    res=collections.Counter(); bad=[]
    for Q in Qs:
        T=tapeQ(Q); p=0; prevQ=Q
        for it in range(60):
            T,p2,n=until_lv(T,p)
            if p2 is None: break
            Q2=Qof(T,p2)
            a,b=mu(prevQ),mu(Q2)
            k='<' if b<a else '=' if b==a else '>'
            res[k]+=1
            if k!='<' and len(bad)<12: bad.append((bl(prevQ),a,bl(Q2),b))
            prevQ=Q2; p=p2
    return res,bad
if __name__=='__main__':
    if sys.argv[1]=='exh':
        Qs=('00'+''.join(b) for L in range(1,int(sys.argv[2])+1) for b in itertools.product('01',repeat=L))
    else:
        random.seed(int(sys.argv[3])); Qs=('00'+''.join(random.choice('01') for _ in range(int(sys.argv[2]))) for _ in range(int(sys.argv[4])))
    Qs=[q for q in Qs if q[-1]=='1']
    res,bad=check(Qs); print(res)
    for b in bad: print('  ',b)
