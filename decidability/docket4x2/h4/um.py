# u-macro for H4 phase II and prefix simulator
def alt(k): return [1,0]*k
def ustep(u, j):
    """u: list (implicit zeros). returns (kind, u', j')"""
    d=0
    while d<len(u) and u[d]==1: d+=1
    x = u[d+1] if d+1<len(u) else 0
    v = u[d+2:]
    if d%2==1: return 'Z', alt((d-1)//2)+[1,1-x]+v, j+1
    if j%2==1: return 'H', None, j
    return 'S', alt((j-2)//2)+[1,1]+alt(d//2)+[1,1-x]+v, 1
def Sform(L,c,v): return alt((L-1)//2)+[1,1]+alt((c+1)//2)+[1]+list(v)
def psim(P, j, thr, maxsteps=10000, trace=False):
    """simulate on known prefix P with arbitrary suffix. returns ('ok',why) or ('fail',why)"""
    u=list(P)
    for it in range(maxsteps):
        d=0
        while d<len(u) and u[d]==1: d+=1
        if d+2>len(u):
            return ('ok','touch j=%d'%j) if j>=thr else ('fail','touch j=%d u=%s'%(j,u))
        k,u2,j2=ustep(u,j)
        if trace: print(k,j,''.join(map(str,u)))
        if k=='H': return ('ok','halt')
        if k=='S' and j>=thr: return ('ok','S J=%d'%j)
        u,j=u2,j2
    return ('fail','steps')
# TM check
def tm(left_u, j, R=(), maxsteps=10**6):
    # tape dict; head at 0 with B; left cells u[1:], head u[0]; right: 0, 1^j, R
    T={}
    u=left_u
    for i,b in enumerate(u): T[-i]=b
    T[1]=0
    for i in range(j): T[2+i]=1
    for i,b in enumerate(R): T[2+j+i]=b
    q='B'; h=0
    tab={('A',0):(0,-1,'B'),('A',1):None,('B',0):(1,-1,'C'),('B',1):(1,-1,'B'),('C',0):(1,1,'D'),('C',1):(0,1,'D'),('D',0):(1,-1,'A'),('D',1):(1,1,'C')}
    rounds=[]
    for s in range(maxsteps):
        a=tab[(q,T.get(h,0))]
        if a is None: return 'H',rounds
        w,m,q2=a
        T[h]=w; 
        if q=='A' and q2=='B':
            rounds.append((h-1,dict(T)))
        h+=m; q=q2
    return 'X',rounds
if __name__=='__main__':
    import random, itertools
    # verify macro vs TM on random u, j, R empty
    for trial in range(3000):
        n=random.randint(1,14); u=[1]+[random.randint(0,1) for _ in range(n-1)]
        j=random.randint(1,8)
        res,rounds=tm(u,j)
        # macro
        uu,jj=list(u),j; ks=[]
        steps=0
        while True:
            k,u2,j2=ustep(uu,jj); ks.append(k)
            if k=='H': break
            uu,jj=u2,j2; steps+=1
            if steps>5000: break
        assert (res=='H')==(ks[-1]=='H'), (u,j)
        assert len(rounds)==len(ks)-1, (u,j,len(rounds),len(ks))
        # compare final round state
        if rounds:
            h,T=rounds[-1]
            # reconstruct u from tape: head h, leftwards
            lo=min(T)-2
            ur=[T.get(i,0) for i in range(h,lo,-1)]
            # strip
            while ur and ur[-1]==0: ur.pop()
            # recompute macro state before last step
        # also check each round's u
    print('macro==TM ok')
