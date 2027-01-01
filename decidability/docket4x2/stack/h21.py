import sys, itertools, random
from functools import lru_cache
sys.setrecursionlimit(1000000)
X, Y, B, D = 'X', 'Y', 'B', 'D'
@lru_cache(maxsize=None)
def R(s):
    if s[:2] == 'XY': return (D, 'YX' + s[2:])
    if s[:2] == 'XX':
        r = R(s[2:]);  return None if r is None else (r[0], 'Y' + r[1])
    if s[:1] == 'Y':
        r = R(s[1:])
        if r is None: return None
        if r[0] == D: return (B, 'XXX' + r[1])
        r2 = R(r[1])
        if r2 is None: return None
        return (D, r2[1]) if r2[0] == B else (B, 'Y' + r2[1])
    return None
def chain(s, cap=10**6):
    c=[s]
    while len(c)<cap:
        r=R(s)
        if r is None or r[0]!=B: return c, (None if r is None else r[0])
        s=r[1]; c.append(s)
    return c, 'cap'
if __name__=='__main__':
    for s in sys.argv[1:]:
        c,e=chain(s)
        for t in c: print(t)
        print('end', e, len(c)-1)
