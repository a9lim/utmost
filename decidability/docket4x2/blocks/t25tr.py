# T25 1LB---_1RC0LB_1LD0RB_1LA0LC: the left pass as a function on the left list (hand-derived,
# section 7 of 4x2-block-bouncers.md), checked against the machine (t25f.bounce).
# Q L Y = C on the first cell of L, 0 1 Y to its right. tr(L) = what lies behind B when it reaches
# the first cell of Y (independent of Y). None = halts.
import sys, itertools
sys.setrecursionlimit(100000)
from t25f import bounce
def norm(L):
    L=list(L)
    while L and L[-1]==0: L.pop()
    return tuple(L)
def tr(L):
    L=list(L)+[0,0,0,0]          # blanks
    if L[0]==1: return norm([0,1,0]+L[1:])
    if L[:2]==[0,1]:
        r=tr(L[2:]); return None if r is None else norm([0,1]+list(r))
    if L[:3]==[0,0,1]: return None
    if L[:4]==[0,0,0,0]: return norm([0,1,0,1,0,0]+L[4:])
    # 0 0 0 1 1^m 0 x
    m=0
    while L[4+m]==1: m+=1
    x=L[5+m:]
    if m%2==1:
        n=(m+1)//2; t=x
        for _ in range(n):
            t=tr(t)
            if t is None: return None
        return norm([0,1,0,1,0,0]+list(t))
    else:
        n=m//2+1; t=x
        for _ in range(n):
            t=tr(t)
            if t is None: return None
        t=list(t)+[0,0]
        assert t[:2]==[0,1]
        return norm([0,1,0,1,0,0,0]+t[2:])
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 12
    bad=0; tot=0
    for n in range(N+1):
        for L in itertools.product([0,1],repeat=n):
            if n and L[-1]==0: continue
            tot+=1
            r=bounce(list(L))
            a=tr(L)
            b=None if r is None else (norm(r[1]) if r!='long' else 'long')
            if r is not None and r!='long' and r[0]!=2: b=('short',r)
            if a!=b:
                bad+=1
                if bad<10: print('MISMATCH',L,a,b)
    print('checked',tot,'mismatches',bad)
