"""Weighted zone potential with depth: F = sum_z (a*depth + b*[F1]) + c*bombs + d*walls, at wall moments."""
import random, sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from macro import units, audit, T, PATS
def feats(us):
    m=len(us); out=[0,0,0,0,0]
    for j,u in enumerate(us):
        if u[0]==1:
            sentinel = (j==m-1 and u[1]==1 and u[2]==0)
            if sentinel: continue
            out[0]+=m-1-j; out[1]+=u[1]; out[2]+=1
        if u[2]==1: out[3]+=1
        if u[0]>=2: out[4]+=1
    return tuple(out)
def run(q,cells,pos,N,off=700):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off; hist=[]
    for t in range(N):
        if audit.member(PATS,q,tape,pos): return 'enter',hist
        if pos<=1 or pos>=L-2: return 'edge',hist
        a=T[q,tape[pos]]
        if a is None: return 'halt',hist
        if q==0 and tape[pos]==1 and tape[pos-1]==1:
            ww=pos
            while tape[ww+1]==1: ww+=1
            hi=max(i for i in range(L) if tape[i])
            us=units(tape,ww,hi)
            hist.append((t,ww,hi,feats(us),''.join(map(str,tape[ww-1:hi+1]))))
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
    return 'fuel',hist
def gen(rng):
    if rng.random()<0.5:
        m=rng.randint(3,10); t=[1,1]
        pf=rng.choice([0.1,0.3]); pd=rng.choice([0.5,0.9,1.0]); pe=rng.choice([0,0.05,0.1])
        for _ in range(m):
            if rng.random()<pf: t.append(1)
            if rng.random()<0.05: t.append(1)
            t+=[0,1 if rng.random()<pd else 0,1 if rng.random()<pe else 0]
        return t
    span=rng.randint(6,30); p=rng.choice([0.15,0.3,0.45]); return [1,1]+[1 if rng.random()<p else 0 for _ in range(span)]
rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1])
pairs=[]
for k in range(n):
    res,h=run(1,gen(rng),0,60000)
    for a,b in zip(h,h[1:]):
        pairs.append((a,b,b[2]>a[2]))
print(len(pairs),'pairs;', sum(1 for p in pairs if p[2]),'with top growth')
best=[]
for w in [(1,1,0,0,0),(1,1,1,0,0),(2,1,0,0,0),(1,1,0,1,0),(1,1,0,0,1),(2,1,1,1,1)]:
    F=lambda v: sum(x*y for x,y in zip(w,v))
    up=[p for p in pairs if F(p[1][3])>F(p[0][3])]
    gnot=[p for p in pairs if p[2] and not F(p[1][3])<F(p[0][3])]
    best.append((len(up)+len(gnot),len(up),len(gnot),w,up[:3],gnot[:3]))
best.sort(key=lambda x:x[:3])
for x in best[:6]: print(x[:4])
x=best[0]
for p in x[4]+x[5]: print('   ', p[0][3], p[1][3], p[0][4], '->', p[1][4])
