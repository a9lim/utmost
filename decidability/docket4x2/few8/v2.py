import random,sys
from collections import Counter
from region import run
from gen import rgaps,tape_of
def gaps(reg):
    cells=list(reversed(reg))
    ones=[i for i,c in enumerate(cells) if c]
    return tuple(ones[i+1]-ones[i]-1 for i in range(len(ones)-1))
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); lev=int(sys.argv[4])
C=Counter(); R=Counter()
for trial in range(N):
    n=random.randint(1,L)
    # random gap list with geometric-ish gaps
    gs=[random.choice([0,1,1,2,2,3,3,4,5,6,7,8,9,10,11]) for _ in range(n)]
    s='1'
    for g in gs: s='1'+'0'*g+s
    left=tape_of(gs)
    out,r=run(left, PAD=800)
    if len(out)>lev:
        t,p,lo,reg=out[lev]
        g=gaps(reg)
        if g[:2]==(1,2): continue
        key=g
        C[key]+=1
        res = 'glider' if (len(out)>lev+1 and r=='glider' and len(out)==lev+2) else (r if len(out)==lev+1 else 'ret%d'%(len(out)-lev-1))
        R[(key,res)]+=1
for (k,res),v in sorted(R.items(), key=lambda x:-x[1])[:80]: print(v,k,res)
print(len(C))
