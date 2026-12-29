import random, sys, frontev as front, phases
def runone(q,cells,pos,N=300000,off=800):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off
    hi=max([i for i in range(L) if tape[i]]+[pos])
    ev=[]; sw=None
    for t in range(N):
        if t%4==0 and front.audit.member(front.PATS,q,tape,pos): return 'enter',t,ev
        if pos<=2 or pos>=L-3: return 'edge',t,ev
        a=front.T[q,tape[pos]]
        if a is None: return 'halt',t,ev
        if q==0 and tape[pos]==1: sw=(t,pos-1)
        # E event: D or B on blank with 00 behind
        if q in (1,3) and tape[pos]==0 and pos>hi and tape[pos-1]==0 and tape[pos-2]==0 and not front.audit.member(front.PATS,q,tape,pos):
            w=phases.wallpos(tape,pos)
            ts=phases.toks(tape,w,pos-1) if w is not None else None
            s=' '.join(('Z' if x[1]==1 else 'W%d'%x[1]) if x[0]=='Z' else (str(x[1])+('!' if x[2] else '')) for x in ts) if ts else 'nowall'
            ev.append((t,'ABCD'[q],'sweep@%s wall@%s'%(sw[1]-off if sw else None, w-off if w is not None else None),s))
        w_,d,q2=a; tape[pos]=w_; pos+=d; q=q2
        if w_==1 and pos-d>hi: hi=pos-d
    return 'fuel',N,ev
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1]); cnt={}
    for k in range(n):
        span=rng.randint(3,26); cells=[rng.randint(0,1) for _ in range(span)]
        q=rng.randint(0,3); p=rng.randrange(span)
        res,t,ev=runone(q,cells,p)
        cnt[len(ev)]=cnt.get(len(ev),0)+1
        if ev and (len(ev)>=2 or k<300): print(res,t,front.tstr(cells,p,q,0,span-1)); [print('    ',e) for e in ev]
    print(cnt)
