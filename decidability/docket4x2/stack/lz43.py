# lazy-S eager-emission stack machine for #43. cells: 'A','A0','F',('S',m),'R'. top first.
import sys, itertools, random
from functools import lru_cache
sys.setrecursionlimit(200000)
CNT=[0]
@lru_cache(maxsize=None)
def T(l, s):
    CNT[0]+=1
    top, tail = s[0], s[1:]
    if top=='R':
        return T(l, ('A','R'))
    if top=='A':
        return ('F',('S',0))+tail if l=='1' else ('A0',)+tail
    if top=='A0':
        return ('A',('S',0))+tail if l=='0' else None
    if top=='F':
        if l=='0':
            t=T('0',tail); return None if t is None else ('F',)+t
        t=T('1',tail); return None if t is None else T('0',t)
    if top[0]=='S':
        m=top[1]
        if l=='0': return (('S',m+1),)+tail
        if m%2==0:
            j=m//2; t=T('0',tail)
            return None if t is None else ('F',)+(('S',0),)*(j+1)+t
        j=(m-1)//2; t=tail
        for _ in range(j+2):
            t=T('1',t)
            if t is None: return None
        return T('0',t)
    raise Exception(top)
def show(s): return ' '.join(c if isinstance(c,str) else 'S%d'%c[1] for c in s)
def feed(w):
    s=('R',); out=[]
    for l in w:
        s=T(l,s); out.append(s)
        if s is None: break
    return out
if __name__=='__main__':
    for w in sys.argv[1:]:
        for i,s in enumerate(feed(w)):
            print(i+1, w[i], 'stuck' if s is None else '%d %s'%(len(s),show(s)))
