import sys, random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import frontev as F
def topwall(tape,pos):
    for i in range(pos-1,0,-1):
        if tape[i]==1 and tape[i-1]==1: return i
    return None
def run(q,cells,pos,N=300000,off=800):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off; hi=max([i for i in range(L) if tape[i]]+[pos]); out=[]
    for t in range(N):
        if t%4==0 and F.audit.member(F.PATS,q,tape,pos): return 'enter',t,out
        a=F.T[q,tape[pos]]
        if a is None: return 'halt',t,out
        if q==3 and tape[pos]==0 and pos>hi and not F.audit.member(F.PATS,q,tape,pos):
            w=topwall(tape,pos)
            lo=min([i for i in range(L) if tape[i]]+[pos])
            if w is None: s='NOWALL '+''.join(str(tape[i]) for i in range(lo,pos))
            else: s=''.join(str(tape[i]) for i in range(w+1,pos))
            out.append((t,s))
        w_,d,q2=a; tape[pos]=w_; pos+=d; q=q2
        if w_==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,out
rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1]); cnt={}
for k in range(n):
    span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
    q=rng.randint(0,3); p=rng.randrange(span)
    res,t,out=run(q,cells,p)
    if len(out)>=int(sys.argv[3]):
        print(res,t,F.tstr(cells,p,q,0,span-1))
        for e in out: print('   t=%-6d %s[D]'%e)
