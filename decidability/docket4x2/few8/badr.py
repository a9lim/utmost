import random,sys
from collections import Counter
from region import run
from gen import rgaps,tape_of
def gl(cells):
    ones=[i for i,c in enumerate(cells) if c]
    return tuple(ones[i+1]-ones[i]-1 for i in range(len(ones)-1))
def isT0(g): return g[:5]==(1,1,2,1,2)
def visit_gaps(left,out,i,PAD):
    t,p,lo,reg=out[i]
    # reconstruct: need cumulative touched; use tape snapshot instead
    return None
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); KS=[int(x) for x in sys.argv[4].split(",")]
C=Counter(); bad=Counter(); ex={}
for trial in range(N):
    gs=[1]+[random.choice(KS)]+[random.choice([0,1,2,3,4,5,6,7,8,9,10,11,12,13]) for _ in range(random.randint(1,L))]
    left=tape_of(gs)
    PAD=1500
    out,r=run(left, PAD=PAD)
    if len(out)<2: C[r]+=1; continue
    t,p,lo,reg=out[1]
    orig=bytearray(PAD)+bytearray(left)
    cells=list(reversed(list(orig[:lo])+list(reg)))
    while cells and cells[-1]==0: cells.pop()
    g=gl(cells)
    if g[:2]==(1,2): C['G']+=1
    elif isT0(g): C['T0']+=1
    else:
        C['bad']+=1; key=(tuple(gs[:5]),g[:8]); bad[key]+=1; ex.setdefault(key,gs)
print(dict(C))
for k,v in bad.most_common(40): print(v,k, ex[k][:14])
