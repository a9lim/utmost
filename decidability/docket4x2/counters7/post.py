import sys, random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import frontev as F
def run(q,cells,pos,N=300000,off=800):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off; hi=max([i for i in range(L) if tape[i]]+[pos]); sw=None; out=[]
    for t in range(N):
        if t%4==0 and F.audit.member(F.PATS,q,tape,pos): return 'enter',t,out
        a=F.T[q,tape[pos]]
        if a is None: return 'halt',t,out
        if q==0 and tape[pos]==1: sw=pos-1
        crossing = (q==2 and tape[pos]==0 and pos>hi and tape[pos-1]==0 and tape[pos-2]==0 and tape[pos-3]==0)
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
        if crossing and not F.audit.member(F.PATS,q,tape,pos):
            lo=min(i for i in range(L) if tape[i])
            s=''.join(str(tape[i]) for i in range(lo,pos+2))
            # mark sweep start with |
            k=(sw-lo) if sw is not None else 0
            out.append((t, s[:k]+'|'+s[k:]))
        if w==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,out
rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1]); cnt={}
for k in range(n):
    span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
    q=rng.randint(0,3); p=rng.randrange(span)
    res,t,out=run(q,cells,p)
    cnt[(res,len(out))]=cnt.get((res,len(out)),0)+1
    if len(out)>=int(sys.argv[3]):
        print(res,t,F.tstr(cells,p,q,0,span-1))
        for e in out: print('   t=%-6d %s'%e)
print(sorted(cnt.items()))
