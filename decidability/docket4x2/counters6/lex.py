"""Is the tape right of the wall lexicographically increasing from the top between wall moments?"""
import random, sys
sys.path.insert(0,'/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4dfd5ff4fcc88656/decidability/docket4x2/counters3')
import audit
SPEC='0LA1LB_0RC1RB_1LA0RD_0RB---'
T=audit.parse(SPEC)
def run(q,cells,pos,N,off=600):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off; snaps=[]
    for t in range(N):
        if pos<=1 or pos>=L-2: return 'edge',snaps
        a=T[q,tape[pos]]
        if a is None: return 'halt',snaps
        if q==0 and tape[pos]==1 and tape[pos-1]==1:
            ww=pos
            snaps.append((t,ww,tape[:]))
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
    return 'fuel',snaps
rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
n=int(sys.argv[1]); bad=0; tot=0; down=0
for k in range(n):
    span=rng.randint(4,30); p=rng.choice([0.1,0.2,0.3,0.5])
    cells=[1,1]+[1 if rng.random()<p else 0 for _ in range(span)]
    res,snaps=run(1,cells,0,4000)
    for (t1,w1,a),(t2,w2,b) in zip(snaps,snaps[1:]):
        if w1!=w2: continue
        tot+=1
        ch=[i for i in range(len(a)) if a[i]!=b[i]]
        if not ch: continue
        hi=max(ch)
        if a[hi]==1:
            bad+=1
            if bad<=8:
                lo=w1-2; top=max(hi, max(i for i in range(len(a)) if a[i]))+2
                print('FAIL t=%d..%d hi=%d'%(t1,t2,hi-w1), ''.join(map(str,a[lo:top])), '->', ''.join(map(str,b[lo:top])))
print('pairs',tot,'top change 1->0:',bad)
