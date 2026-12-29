# macro model with absolute positions. Z at p: D on p, 1 1 at p-1,p-2, l from p-3 leftwards.
import sys, random
from t3macro import hd, tl, trim
def lpx(l, r, x):
    while True:
        if hd(l)==0: return ('Z', tl(l), r, x+1)
        if hd(tl(l))==0: l=l[2:]; r=[1,0]+r; x-=2; continue
        if hd(l[2:])==1: l=l[3:]; r=[1,0,0]+r; x-=3; continue
        if hd(l[3:])==1: l=l[4:]; r=[1,1,0,0]+r; x-=4; continue
        return ('halt',)
def rpx(l, w, y):
    while True:
        a,b,c=hd(w),hd(tl(w)),hd(w[2:])
        if a==1: return ([1,1]+l, [1]+w[1:], y-1, 'one')
        if b==1: l=[1,1]+l; w=w[2:]; y+=2; continue
        if c==1: l=[0,1,1]+l; w=w[3:]; y+=3; continue
        return ([1,1]+l, [1,0,1]+w[3:], y-1, 'end' if not trim(w) else 'ooo')
def bouncex(l, w, p):
    if hd(w)==0: return lpx([1]+l, [1]+w[1:], p-1), None
    l2, r2, x, kind = rpx(l, w[1:], p+1)
    return lpx(l2, r2, x), (x, kind)
def tape(l, w, p):
    t={p-1:1,p-2:1}
    for i,v in enumerate(l): t[p-3-i]=v
    for i,v in enumerate(w): t[p+i]=v
    return t
def show(t, p, lo, hi):
    return ''.join(('D' if i==p else '') + str(t.get(i,0)) for i in range(lo,hi+1))
if __name__=='__main__':
    l=[int(c) for c in sys.argv[1]][::-1]; w=[int(c) for c in sys.argv[2]]
    p=0; lo=-len(l)-3; rows=[]
    for k in range(int(sys.argv[3])):
        t=tape(l,w,p); rows.append((t,p))
        (m, rt) = bouncex(l,w,p)
        if m[0]=='halt': rows.append('halt'); break
        _,l,w,p=m; l=trim(l); w=trim(w)
        lo=min(lo,p-3-len(l))
    hi=max(max([k for k,v in r[0].items() if v]+[0]) for r in rows if r!='halt')
    for r in rows:
        if r=='halt': print('halt'); break
        t,p=r; print(show(t,p,lo,hi+2))
