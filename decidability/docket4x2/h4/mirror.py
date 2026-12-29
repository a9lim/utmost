# exact mirror of the planned Lean definitions
def hd0(l): return l[0] if l else 0
def tl0(l): return l[1:] if l else []
def flip(x): return 1-x
def walk(h,l,r):
    while True:
        if h==1:
            if not l: return ([],[1]+r)
            h,l,r=l[0],l[1:],[1]+r
        else: return (l,r)
def stop(acc,r):
    if hd0(acc)==1: return None
    return (tl0(tl0(acc)), hd0(tl0(acc)), [0,1]+r)   # tape (left, head, right)
def sweep(acc,r):
    while True:
        if not r: return stop([1,1]+acc,[])
        if len(r)==1: return stop([flip(r[0]),1]+acc,[])
        y,z,rest=r[0],r[1],r[2:]
        if z==1: acc=[flip(y),1]+acc; r=rest
        else: return stop([flip(y),1]+acc,rest)
def round_(t):
    l,h,r=t
    l2,r2=walk(h,l,r)
    return sweep([flip(hd0(l2))]+tl0(l2), r2)
def cfg(u,r): return (tl0(u),hd0(u),r)
def lead1(u):
    d=0
    while d<len(u) and u[d]==1: d+=1
    return d
def alt(m): return [1,0]*m
def pairs(m,v): return [0,1]*m+v
def Sform(a,b,v): return alt(a)+[1,1,1]+pairs(b,v)
def good(thr,P,r):
    return hd0(P)==1 and len(r)>=1 and r[0]==0 and all(x==1 for x in r[1:]) and len(r)-1>=thr
def psim(g,fuel,closed,P,r,stats):
    if fuel==0: return False
    if g(P,r): stats['good']+=1; return True
    if closed or lead1(P)+2<=len(P):
        t=round_(cfg(P,r))
        if t is None: stats['halt']+=1; return True
        return psim(g,fuel-1,closed,[t[1]]+t[0],t[2],stats)
    stats['branch']+=1
    return psim(g,fuel-1,True,P,r,stats) and psim(g,fuel-1,False,P+[0],r,stats) and psim(g,fuel-1,False,P+[1],r,stats)
def zstep(u):
    d=lead1(u); x=hd0(u[d+1:]); v=u[d+2:]
    return alt((d-1)//2)+[1,flip(x)]+v
if __name__=='__main__':
    import random
    # check Z-round and S-round lemmas vs round_
    for _ in range(20000):
        u=[1]+[random.randint(0,1) for _ in range(random.randint(0,10))]
        j=random.randint(1,8); R=[random.randint(0,1) for _ in range(random.randint(0,6))]
        r=[0]+[1]*j+R
        t=round_(cfg(u,r)); d=lead1(u)
        if d%2==1:
            assert t==cfg(zstep(u),[0]+[1]*(j+1)+R)
        else:
            if t is not None:
                assert t[1]==1 and t[2][:2]==[0,1]
                Rp=t[2][2:]
                assert len(Rp)<len(R) or (R==[] and Rp==[]) , (u,r,t)
                assert any(R[k:]==Rp for k in range(1,len(R)+2)) or Rp==[]
            if R==[]:
                if j%2==1: assert t is None
                else:
                    x=hd0(u[d+1:]); v=u[d+2:]
                    assert t==cfg(Sform((j-2)//2,d//2,[flip(x)]+v),[0,1]), (u,j,t)
    print('round lemmas ok')
    import itertools
    for a in range(0,8):
        thr=2*a+3; g=lambda P,r,thr=thr: good(thr,P,r)
        for (b,openv) in [(1,[]),(2,None)]:
            P = Sform(a,1,[]) if b==1 else alt(a)+[1,1,1]+pairs(2,[])
            st={'good':0,'halt':0,'branch':0}
            ok=psim(g,200,False,P,[0,1],st)
            print('a=%d b%s%d ok=%s'%(a,'=' if b==1 else '>=',b,ok),st)
    st={'good':0,'halt':0,'branch':0}
    print('base', psim(lambda P,r: False,200,False,alt(8),[0,1],st),st)
    # left visit
    def zcheck(fuel,closed,P):
        for i in range(fuel):
            d=lead1(P)
            if not closed and d+2>len(P): return False
            if d%2==0: return True
            P=zstep(P)
        return False
    print('lv open alt5', zcheck(20,False,alt(5)), [zcheck(20,True,alt(m)+[1,1]) for m in range(5)])
