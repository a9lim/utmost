import random, sys, frontev as front
def wall(tape,pos):
    for i in range(pos-1,0,-1):
        if tape[i]==1 and tape[i-1]==1:
            return i
    return None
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
        if q==1 and tape[pos]==0 and pos>hi and tape[pos-1]==0 and tape[pos-2]==0 and not front.audit.member(front.PATS,q,tape,pos):
            w=wall(tape,pos)
            n1=sum(tape[(w+1 if w is not None else 0):pos])
            n1all=sum(tape)
            ev.append((t,n1,n1all,w-off if w is not None else None))
        w_,d,q2=a; tape[pos]=w_; pos+=d; q=q2
        if w_==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,ev
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1]); bad=0; bad2=0; tot=0; hist={}
    for k in range(n):
        span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
        q=rng.randint(0,3); p=rng.randrange(span)
        res,t,ev=runone(q,cells,p)
        for e in ev: hist[e[1]]=hist.get(e[1],0)+1
        for a,b in zip(ev,ev[1:]):
            tot+=1
            if b[1]>=a[1] and a[3]==b[3]: bad+=1; print('NOTDEC1',res,front.tstr(cells,p,q,0,span-1),ev)
            if b[2]>=a[2]: bad2+=1
    print('pairs',tot,'bad(right of wall, same wall)',bad,'bad(all ones)',bad2, 'hist n1',sorted(hist.items()))
