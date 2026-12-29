import sys, random, itertools
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-a3af772d239d6df49/decidability/docket4x2/family2')
from mitm import Mitm, parse_machine, run, show
from collections import Counter
src=open(sys.argv[1]).read(); m=sys.argv[2]; N=int(sys.argv[3]); Lmax=int(sys.argv[4]); seed=int(sys.argv[5]) if len(sys.argv)>5 else 0
tm=parse_machine(m); M=Mitm(src); random.seed(seed)
out=Counter(); bad=[]
for _ in range(N):
    q=random.randrange(4); s=random.randrange(2)
    left=[random.randrange(2) for _ in range(random.randrange(Lmax))]
    right=[random.randrange(2) for _ in range(random.randrange(Lmax))]
    if not M.exempt(q,left,s,right): continue
    o,v,t=run(tm,M,q,left,s,right,steps=200000,maxv=300)
    out[o]+=1
    if o not in('closed','halt'): bad.append((len(v),show(left,s,right,q)))
print(out)
for b in bad[:10]: print(b)
