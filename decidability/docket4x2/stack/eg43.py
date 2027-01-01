# eager stack machine for #43. stack: tuple, top first, 'R' at the bottom.
# T(l, s) -> list of stacks (branches); [] means every branch is stuck (the test holds trivially).
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
CALLS=[0]
@lru_cache(maxsize=None)
def T(l, s):
    CALLS[0]+=1
    top, tail = s[0], s[1:]
    if top=='R': return T(l, ('A','R'))
    out=[]
    if top=='A':
        if l=='1': return (('F','S')+tail,)
        return (('A0',)+tail,)
    if top=='A0':
        if l=='0': return (('A','S')+tail,)
        return ()
    if top=='F':
        if l=='0': return tuple(('F',)+t for t in T('0',tail))
        return tuple(u for t in T('1',tail) for u in T('0',t))
    if top=='D':
        if l=='1': return T('0',tail)
        return (('D0',)+tail,)
    if top=='D0':
        if l=='0': return tuple(('D',)+t for t in T('1',tail))
        return ()
    if top=='So':
        if l=='0': return tuple(('D',)+u for t in T('1',tail) for u in T('1',t))
        return ()
    if top=='S':
        a = tuple(u for t in T('0',tail) for u in T(l,('A',)+t))
        b = T(l, ('So',)+tail)
        return a+b
    raise Exception(top)
def feed(word, show=False):
    states=[('R',)]
    hist=[]
    for i,l in enumerate(word):
        new=[]
        for s in states: new.extend(T(l,s))
        # dedupe
        states=list(dict.fromkeys(new))
        hist.append(states)
        if show: print(i+1, l, len(states), max((len(s) for s in states),default=0), ' | '.join(' '.join(s) for s in states[:3]))
        if not states: break
    return hist
if __name__=='__main__':
    feed(sys.argv[1], True)
