import sys, random, collections
from sim import parse, S
spec=sys.argv[1]; T=parse(spec); random.seed(1)
m=len(spec.split('_'))
cntL=collections.Counter(); cntR=collections.Counter()
def run(q,tape,pos,steps):
    hist=[]
    for t in range(steps):
        x=tape.get(pos,0); a=T[(q,x)]
        hist.append((q,pos,dict(tape)))
        if a is None: return hist,'H'
        w,d,q=a; tape[pos]=w; pos+=d
        nz=[i for i,v in tape.items() if v]
        if not nz or pos>max(nz) or pos<min(nz):
            # check sweeper
            return hist,'E'
    return hist,'?'
K=int(sys.argv[2]); n=int(sys.argv[3])
lens=collections.Counter()
for it in range(n):
    L=K; tape={i:random.randint(0,1) for i in range(L)}
    q=random.randrange(m); pos=random.randrange(L)
    hist,r=run(q,tape,pos,5000)
    lens[r]+=1
    for (q,p,tp) in hist[len(hist)//2:]:
        nz=[i for i,v in tp.items() if v]
        if not nz: continue
        lw=''.join(str(tp.get(i,0)) for i in range(p-1,min(nz)-1,-1))  # near first
        rw=''.join(str(tp.get(i,0)) for i in range(p+1,max(nz)+1))
        cntL[lw[:8]]+=1; cntR[rw[:8]]+=1
print(lens)
print('L near-first prefixes:', cntL.most_common(25))
print('R near-first prefixes:', cntR.most_common(25))
