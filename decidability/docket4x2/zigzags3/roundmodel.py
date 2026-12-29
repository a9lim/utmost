"""T22 post-growth stage as a token-level round map (zigzags3 lane, notes 4x2-zigzags.md §11).

A clean state: A on a slot, R = 0 1 then blanks, L = x ++ [1,1] ++ beyond (x nearest first).
Claim checked here: from clean(x), x = tokL(ts) ++ 0 0 ++ x2, the run reaches clean(tokL(ts2) ++ x2)
for an explicit ts2 (or ends the phase / halts), never reading x2.
Tokens nearest first: 'b' = 0 1 0 (block), 'e' = 1 (eat)."""
from t22 import *
import sys
def tokL(ts):
    out=[]
    for t in ts: out+= [1] if t=='e' else [0,1,0]
    return out
def parse(x):
    """left sweep parse of x (nearest first, blank beyond): (ts, kind, rest)"""
    ts=[]; i=0
    g=lambda j: x[j] if j<len(x) else None
    while True:
        a=g(i)
        if a is None: return ts,'barrier',[]
        if a==1: ts.append('e'); i+=1; continue
        b=g(i+1)
        if b is None: return ts,'halt',[]       # 0 then the barrier's 11: 0 1 1 halts
        if b==1:
            c=g(i+2)
            if c is None or c==1: return ts,'halt',[]
            ts.append('b'); i+=3; continue
        return ts,'turn',x[i+2:]
def wall(pre):
    """wall transducer: pre = tokens read before the break's [b, e], nearest first.
    Consumed from its end. Returns the token list prepended to Y after resolution."""
    out=[]   # nearest first, to be placed before Y (later outputs go nearer)
    mode='n'; p=list(pre)
    while True:
        if not p:
            end = 'E1' if mode=='n' else 'E2'; break
        t=p.pop()
        if t=='b': out=['b']+out; continue
        # t == 'e'
        if not p:
            end = 'E2' if mode=='n' else 'E3'; break
        t2=p.pop(); assert t2=='b'
        if mode=='n': out=['b']+out; mode='e'
        else: out=['e','b']+out
    res={'E1':['b']*3,'E2':['b']*5,'E3':['b']*4+['e','b']}[end]
    return res+out
def round_map(x):
    ts,kind,x2=parse(x)
    if kind!='turn': return kind,None,None
    if all(t=='b' for t in ts): return 'a', ['b']*(len(ts)+1), x2
    if ts[0]=='e' and all(t=='b' for t in ts[1:]): return 'b', ['b']*(len(ts)+2), x2
    # case (i): last eat not first
    ie=max(j for j,t in enumerate(ts) if t=='e')
    assert ie>=1 and ts[ie-1]=='b'
    pre=ts[:ie-1]; m=len(ts)-ie-1
    return 'c', wall(pre)+['b']*(m+1), x2
def real_clean_states(x, maxc=200000):
    L=x+[1,1]; R=[0,1]; seen=[]
    def cb(c,L,R):
        if trim(R)==[0,1]:
            b=split(L); seen.append(tuple(L[:b]))
    r=run_phase(L,R,maxc=maxc,cb=cb)
    return seen,r
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
    bad=0; kinds={}
    for t in range(N):
        x=[rng.randint(0,1) for _ in range(rng.randint(0,n))]
        y=[]
        for v in x:
            if v==1 and y and y[-1]==1: v=0
            y.append(v)
        if y and y[-1]==1: y[-1]=0
        x=y
        k,ts2,x2=round_map(x)
        kinds[k]=kinds.get(k,0)+1
        seen,r=real_clean_states(x, maxc=20000)
        if k in ('barrier','halt'):
            if r[0]!=('end' if k=='barrier' else 'halt') or r[1]!=0:
                bad+=1; print('BAD end',x,k,r) if bad<5 else None
            continue
        target=tuple(tokL(ts2)+x2)
        if target not in seen:
            bad+=1
            if bad<5: print('BAD',k,x,ts2,x2,seen[:6],r)
    print(kinds,'mismatches',bad)
