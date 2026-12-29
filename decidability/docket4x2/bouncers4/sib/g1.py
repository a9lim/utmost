# G1-event model of the sibling: G1(l, r) = B on a 0 cell, l left (nearest first), r right (tape order)
def z(w): return all(x==0 for x in w)
def hd(w,i=0): return w[i] if i<len(w) else 0
def tl(w,k=1): return w[k:]
def g1run(l, r, fuel=10**6, events=None, front=True):
    """from G1(l,r); return outcome at next frontier visit: ('B', r) / ('A',) / ('halt',)"""
    l=list(l); r=list(r); pos=0
    first=True
    while fuel>0:
        fuel-=1
        if z(l) and not first and front:
            return ('B', r, pos)
        first=False
        if events is not None: events.append((pos, list(l), list(r)))
        if hd(r)==1:
            if hd(r,1)==1: return ('halt',)
            if hd(r,2)==0:   # (a)
                l=[1,0,1]+l; r=tl(r,3); pos+=3; continue
            # (b) slip
            l=[1]+l; r=[1,0]+tl(r,3); pos+=1; continue
        # r0 == 0
        if hd(l)==0:  # (c)
            l=tl(l); r=[1,0]+tl(r,1); pos-=1; continue
        # (d) AL(l[1:], 0 1 0 r[1:])
        al=tl(l); ar=[0,1,0]+tl(r,1); apos=pos-2
        while True:
            if z(al): return ('A',)
            if al[0]==0: al=tl(al); ar=[0]+ar; apos-=1; continue
            if hd(al,1)==1: al=tl(al,2); ar=[0,1]+ar; apos-=2; continue
            # 1 0 -> G1 at the 0
            l=tl(al,2); r=[1]+ar; pos=apos-1; break
    return ('fuel',)
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return w
if __name__=='__main__':
    import itertools, sys
    from sim import frontier_next
    bad=0;n=0
    for L in range(0,16):
        for r in itertools.product([0,1],repeat=L):
            r=list(r)
            if r and r[-1]==0: continue
            o=g1run([],r)
            if o[0]=='B': o=('B',strip(o[1]))
            m=frontier_next(1,r)
            if m[0]=='halt': mo=('halt',)
            elif m[1]==0: mo=('A',)
            elif m[1]==1: mo=('B',strip(m[2]))
            else: mo=('?',)
            n+=1
            if o!=mo:
                bad+=1
                if bad<5: print(r,o,mo)
    print(n,'bad',bad)
