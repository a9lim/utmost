import sys, collections
sys.setrecursionlimit(10000)
import m1
def isS(n): return '00' not in bin(n)[2:]
N=1<<19
Sl=[n for n in range(1,N) if isS(n)]
rank={n:i+1 for i,n in enumerate(Sl)}
for V,name in ((m1.D,'D'),(m1.A,'A')):
    shifts={}
    for n in Sl:
        if n>=1<<16: break
        m1.cnt[0]=0
        d=V(n)
        if d is None: continue
        if d in rank: shifts[n]=rank[d]-rank[n]
    for p in range(2,15):
        g=collections.defaultdict(set)
        for n,s in shifts.items():
            if n.bit_length()>=p+2: g[n%(1<<p)].add(s)
        bad=[(bin(k)[2:].zfill(p),sorted(v)[:5]) for k,v in g.items() if len(v)>1]
        print(name,p,'classes',len(g),'conflicting',len(bad), bad[:3])
