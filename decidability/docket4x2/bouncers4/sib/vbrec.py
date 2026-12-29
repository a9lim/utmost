# the VB recursion for the sibling: B on a 0 cell v, right word r (cells v+1..)
import sys
sys.setrecursionlimit(100000)
def hd(w,i=0): return w[i] if i<len(w) else 0
def flip(o):
    if o[0]=='i': return ('ii',[1]+o[1])
    if o[0]=='ii': return ('i',[0]+o[1])
    return o
def VB(r):
    if hd(r)==0: return ('i', list(r))
    if hd(r,1)==1: return ('halt',)
    if hd(r,2)==1: return flip(VB([1,0]+r[3:]))
    o=VB(r[3:])
    if o[0]=='i': return ('i',[0,0,1]+o[1])
    if o[0]=='ii': return flip(VB([1,0]+o[1]))
    return o
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return w
def F(r):
    o=VB(r)
    if o[0]=='i': return ('B',strip([1]+o[1]))
    if o[0]=='ii': return ('A',)
    return ('halt',)
if __name__=='__main__':
    import itertools
    from sim import frontier_next
    bad=0;n=0
    for L in range(0,19):
        for r in itertools.product([0,1],repeat=L):
            r=list(r)
            if r and r[-1]==0: continue
            o=F(r)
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
