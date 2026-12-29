import sys, random, collections
from t13 import *
# At each left turn (D0 right after C0, or D0 right after B1 with the head at the hull's left end)
# record: hull_left, L, R (interior walls), W. Report per-bounce changes of R - hull_left,
# L - hull_left, W, and of the garbage span R - L.
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); span=int(sys.argv[3])
dRrel=collections.Counter(); dspan=collections.Counter(); dW=collections.Counter(); dLrel=collections.Counter()
spanup=0; tot=0; worst=[]
for run in range(n):
    m=rand_cfg(random.randint(4,span),random.choice([.3,.5,.7]))
    prev=None; rec=[]
    while m.steps<300000:
        if inN(m): break
        q=m.q; h=m.t.get(m.p,0)
        if T[(q,h)] is None: break
        if (q,h)==(1,0) and prev==(3,0):   # R1 turn
            ks=[k for k,v in m.t.items() if v]; lo,hi=min(ks),max(ks)
            ws=[i for i in range(lo,hi) if m.t.get(i,0)==m.t.get(i+1,0) and i!=m.p-1]
            if ws: rec.append((lo,min(ws),max(ws),len(ws),hi))
        prev=(q,h); m.step()
    for a,b in zip(rec[2:],rec[3:]):
        tot+=1
        dRrel[(b[2]-b[0])-(a[2]-a[0])]+=1
        dLrel[(b[1]-b[0])-(a[1]-a[0])]+=1
        dspan[(b[2]-b[1])-(a[2]-a[1])]+=1
        dW[b[3]-a[3]]+=1
        if (b[2]-b[1])>(a[2]-a[1]): spanup+=1
print('R1-to-R1 pairs',tot)
print('d(R-hull_left)',sorted(dRrel.items()))
print('d(L-hull_left)',sorted(dLrel.items()))
print('d(R-L)',sorted(dspan.items()))
print('dW',sorted(dW.items()))
