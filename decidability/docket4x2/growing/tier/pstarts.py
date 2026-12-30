"""Concrete start configurations from an exempt pattern, for `utmost rank --closed-search`.

python3 pstarts.py SPEC PATTERN K SEED prints K configurations: a random instance of
PATTERN (Q:LEFT[HEAD]RIGHT, regular expressions in tape order, as `--exempt` reads them), run
0 to 8 steps, trimmed to its 1s and the head. For #24 every such start from `C:[0]001000.*`
gives a closed set that holds the visits (4x2-growing-tier.md 7.3).
"""
import random, re, sys
def parse(spec):
    T={}
    for q,st in enumerate(spec.split('_')):
        for s in range(2):
            t=st[3*s:3*s+3]
            T[(q,s)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def sample(rx,rnd,lo=0,hi=30):
    r=re.compile(rx)
    for _ in range(20000):
        w=''.join(rnd.choice('01') for _ in range(rnd.randint(lo,hi)))
        if r.fullmatch(w): return w
    return None
def gen(spec,pat,k,seed):
    T=parse(spec); rnd=random.Random(seed); out=[]
    m=re.fullmatch(r'([A-D]+):(.*)\[([01])\](.*)',pat)
    qs,L,h,R=m.groups()
    tries=0
    while len(out)<k and tries<400:
        tries+=1
        q=ord(rnd.choice(qs))-65
        l=sample(L,rnd); r=sample(R,rnd,8,40)
        if l is None or r is None: continue
        tape={i:int(c) for i,c in enumerate(l+h+r)}; x=len(l)
        ok=True
        for _ in range(rnd.choice([0,1,2,3,5,8])):
            t=T[(q,tape.get(x,0))]
            if t is None: ok=False; break
            tape[x]=t[0]; x+=t[1]; q=t[2]
        if not ok: continue
        ones=[p for p,v in tape.items() if v]; lo=min(ones+[x]); hi=max(ones+[x])
        Ls=''.join(str(tape.get(p,0)) for p in range(lo,x)); Rs=''.join(str(tape.get(p,0)) for p in range(x+1,hi+1))
        out.append(f"{'ABCD'[q]}:{Ls}[{tape.get(x,0)}]{Rs}")
    return out
if __name__=='__main__':
    for c in gen(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])): print(c)
