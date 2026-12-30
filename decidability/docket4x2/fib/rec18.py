#!/usr/bin/env python3
"""rec18.py: #18's excursions as a recursion on lists (cells from the excursion's first cell),
checked against the machine. Words are tuples of 0/1; None is a halt.

  inc(0v) = 1v;  inc(1v) = (not h) :: u  for u = inc(v), h its head   (E_B, exit = head)
  EA(0v) = halt; EA(1v) = G(inc v)
  ED(0v) = G(EA v); ED(1v) = G(ED v)
  G(u) = (not h') :: u'  with u' = inc(u) if head(u) = 0, ED(u) if head(u) = 1
The exit state is C when the result starts with 1, B when with 0.
"""
import sys
sys.setrecursionlimit(100000)
from fx import *

def hd(w): return w[0] if w else 0
def tl(w): return w[1:]

def inc(w):
    if hd(w) == 0: return (1,) + tl(w)
    u = inc(tl(w)); return (1 - hd(u),) + u

LOG = None
def G(u, depth):
    if u is None: return None
    if hd(u) == 0: u2 = (1,) + tl(u)
    else: u2 = ED(u, depth + 1, second=True)
    if u2 is None: return None
    return (1 - hd(u2),) + u2

def EA(w, depth=0):
    if hd(w) == 0: return None
    return G(inc(tl(w)), depth)

def ED(w, depth=0, second=False):
    if LOG is not None: LOG.append((depth, second, w))
    if hd(w) == 0: r = EA(tl(w), depth + 1)
    else: r = ED(tl(w), depth + 1)
    return G(r, depth)

def EB(w): return inc(w)

def check(N):
    T = machine(18)
    bad = 0
    for w in words(N):
        for q, f in ((0, EA), (1, EB), (3, ED)):
            r = exc(T, q, w)
            g = f(w)
            if r[0] == 'halt': ok = g is None
            else: ok = g is not None and trim(g) == r[2] and (2 if hd(g) else 1) == r[1]
            if not ok:
                bad += 1
                if bad < 5: print('mismatch', Q(q), S(w), r, g)
    print('checked to', N, 'mismatches', bad)

if __name__ == '__main__':
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
