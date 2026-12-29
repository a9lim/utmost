import random, sys, frontev as front
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','counters6'))
import fpot
def Fat(tape,pos):
    w=None
    for i in range(pos-1,0,-1):
        if tape[i]==1 and tape[i-1]==1: w=i;break
    if w is None:
        ones=[i for i,x in enumerate(tape) if x]
        if not ones: return 0
        cells=tape[ones[0]:]; ph='BL'
    else:
        while tape[w+1]==1: w+=1
        cells=tape[w+1:]; ph='W'
    cells=list(cells)
    while cells and cells[-1]==0: cells.pop()
    return fpot.F(cells,ph)
def runone(q,cells,pos,N=300000,off=800):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off
    hi=max([i for i in range(L) if tape[i]]+[pos])
    ev=[]
    for t in range(N):
        if t%4==0 and front.audit.member(front.PATS,q,tape,pos): return 'enter',t,ev
        if pos<=2 or pos>=L-3: return 'edge',t,ev
        a=front.T[q,tape[pos]]
        if a is None: return 'halt',t,ev
        if q in (1,3) and tape[pos]==0 and pos>hi and tape[pos-1]==0 and tape[pos-2]==0 and not front.audit.member(front.PATS,q,tape,pos):
            ev.append((t,'ABCD'[q],Fat(tape,pos)))
        w_,d,q2=a; tape[pos]=w_; pos+=d; q=q2
        if w_==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,ev
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1]); bad=0; tot=0; zeroF=0
    for k in range(n):
        span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
        q=rng.randint(0,3); p=rng.randrange(span)
        res,t,ev=runone(q,cells,p)
        Ds=[e for e in ev if e[1]=='B']
        for e in Ds:
            tot+=1
            if e[2]==0: zeroF+=1
        for a,b in zip(Ds,Ds[1:]):
            if b[2]>=a[2]:
                bad+=1; print('NOTDEC',res,front.tstr(cells,p,q,0,span-1),Ds)
    print('E-events',tot,'with F=0',zeroF,'nondecreasing pairs',bad)
