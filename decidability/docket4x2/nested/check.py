import sys
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-a339bb87a93e3908c/decidability/docket4x2/ind')
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-a339bb87a93e3908c/decidability/docket4x2')
from vis import mach, visit
import m1
M=mach('---1LB_1RC0LB_0RB0LD_1LA0LD','L')
def word(n):
    w=[]
    while n: w.append(n&1); n>>=1
    return tuple(w)
def val(w): return sum(x<<i for i,x in enumerate(w))
bad=0
for n in range(1<<13):
    for q,f in ((0,m1.A),(1,m1.B),(3,m1.D)):
        m1.cnt[0]=0
        r=f(n)
        s,w=visit(M,q,word(n),steps=10**6)
        if r is None: ok = (s=='H')
        else: ok = isinstance(s,int) and val(w)==r and s==(2 if r&1 else 1)
        if not ok: bad+=1; print(n,q,r,s,w) if bad<10 else None
print('bad',bad)
