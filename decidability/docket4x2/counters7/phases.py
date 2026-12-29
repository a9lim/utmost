import random, sys, frontev as front, parse
def wallpos(tape,pos):
    for i in range(pos-1,0,-1):
        if tape[i]==1 and tape[i-1]==1:
            w=i
            while tape[w+1]==1: w+=1
            return w
    return None
def toks(tape,w,hi):
    out=[];i=w+1
    while i<=hi:
        if tape[i]==1:
            z=0
            while tape[i]==1: z+=1;i+=1
            out.append(('Z',z,i-z))
        else:
            out.append(('U',tape[i+1],tape[i+2],i)); i+=3
    return out
def zinfo(tape,pos,hi):
    w=wallpos(tape,pos)
    if w is None: return 'nowall'
    ts=toks(tape,w,hi)
    s=[]
    for k,t in enumerate(ts):
        if t[0]=='Z':
            nxt=ts[k+1] if k+1<len(ts) else None
            d = nxt[1] if nxt and nxt[0]=='U' else '-'
            s.append('Z%s%s'%('' if t[1]==1 else t[1], d))
        elif t[2]==1: s.append('!%d'%t[1])
    return ' '.join(s)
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
        if q==2 and tape[pos]==0 and pos>hi and not front.audit.member(front.PATS,q,tape,pos):
            ev.append((t,zinfo(tape,pos,hi)))
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
        if w==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,ev
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1])
    for k in range(n):
        span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
        q=rng.randint(0,3); p=rng.randrange(span)
        res,t,ev=runone(q,cells,p)
        ev=[e for e in ev if e[0]>30]
        if ev: print(res,t,front.tstr(cells,p,q,0,span-1),' | '.join('t%d: %s'%e for e in ev))
