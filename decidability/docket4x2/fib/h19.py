#!/usr/bin/env python3
"""h19.py: #19's excursions through one same-position operator H (heavy8).

For #19, G(G(z)) = 0 1 H(z) with H at z's own cells:
  H(0w)            = 1w
  H(1^k)           = halt                      (k >= 1, nothing after)
  H(1^k 0 1 v)     = (10)^((k+1)/2) 1 H(inc v)                  k odd
  H(1^k 0 1 v)     = 0 1 H(1 1 (01)^((k-2)/2) H(inc v))         k even
and ED(1^k 0 1 v) = flip^k(0 1 H(inc v)), ED(1^k) = halt, ED(0v) = G(EA v), EA(1v) = G(inc v).
"""
import sys
sys.setrecursionlimit(100000)
from rec import RECS, hd, tl, inc, flip, words, trim, S

def run1(z):
    k = 0
    while k < len(z) and z[k] == 1: k += 1
    return k

def H(z):
    if hd(z) == 0: return (1,) + tl(z)
    k = run1(z)
    rest = z[k:]
    if not any(rest) : return None          # 1^k then blanks
    if len(rest) < 2 or rest[1] == 0: return None   # 1^k 0 0: not no-00
    v = rest[2:]
    h = H(inc(v))
    if h is None: return None
    if k % 2: return (1, 0) * ((k + 1) // 2) + (1,) + h
    h2 = H((1, 1) + (0, 1) * ((k - 2) // 2) + h)
    return None if h2 is None else (0, 1) + h2

if __name__ == '__main__':
    r = RECS[19]; bad = 0
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    for z in words(N):
        g = r.G(r.G(z)); a = None if g is None else g[2:]
        b = H(z)
        if g is not None and g[:2] != (0, 1): print('not 01', S(z))
        if (a is None) != (b is None) or (a is not None and trim(a) != trim(b)):
            bad += 1
            if bad < 5: print('mismatch', S(z), a and S(trim(a)), b and S(trim(b)))
    print('H closed form, words to', N, 'mismatches', bad)
