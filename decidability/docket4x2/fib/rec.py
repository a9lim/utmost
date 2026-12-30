#!/usr/bin/env python3
"""rec.py: the excursions of #18, #19 and #33 (reflected) as recursions on lists, checked against
the machines. Words are tuples of 0/1, cells from the excursion's first cell; None is a halt. In
all three the exit state is the result's first cell, so no flag is needed.

  inc(0v) = 1v ; inc(1v) = flip(inc v)            flip(u) = (not hd u) :: u
  G(u) = flip(u')  with u' = 1 :: tail u if hd u = 0, else X(u) for the machine's X

#18 (X = ED):  EA(0v) = H, EA(1v) = G(inc v);  ED(0v) = G(EA v),  ED(1v) = G(ED v)
#19 (X = ED):  EA as #18;                     ED(0v) = G(EA v),  ED(1v) = flip(ED v)
#33 (X = EA):  EA(0v) = H, EA(1v) = G(EB v);  EB(0v) = G(EA v),  EB(1v) = G(inc v)
(entry states: #18 and #19 A, B (= inc), D; #33 A, B, C (= inc)).
"""
import sys
sys.setrecursionlimit(100000)
from fx import machine, exc, words, trim, S, Q

def hd(w): return w[0] if w else 0
def tl(w): return w[1:]
def flip(u): return None if u is None else (1 - hd(u),) + u
def inc(w): return (1,) + tl(w) if hd(w) == 0 else flip(inc(tl(w)))

class R18:
    def G(s, u):
        if u is None: return None
        return flip((1,) + tl(u) if hd(u) == 0 else s.ED(u))
    def EA(s, w): return None if hd(w) == 0 else s.G(inc(tl(w)))
    def ED(s, w): return s.G(s.EA(tl(w))) if hd(w) == 0 else s.G(s.ED(tl(w)))
    ops = {0: 'EA', 1: 'inc', 3: 'ED'}

class R19(R18):
    def ED(s, w): return s.G(s.EA(tl(w))) if hd(w) == 0 else flip(s.ED(tl(w)))

class R33:
    def G(s, u):
        if u is None: return None
        return flip((1,) + tl(u) if hd(u) == 0 else s.EA(u))
    def EA(s, w): return None if hd(w) == 0 else s.G(s.EB(tl(w)))
    def EB(s, w): return s.G(s.EA(tl(w))) if hd(w) == 0 else s.G(inc(tl(w)))
    ops = {0: 'EA', 1: 'EB', 2: 'inc'}

RECS = {18: R18(), 19: R19(), 33: R33()}

def op(h, q):
    r = RECS[h]; name = r.ops[q]
    return inc if name == 'inc' else getattr(r, name)

def check(h, N):
    T = machine(h); bad = 0; n = 0
    exitstate = {18: (1, 2), 19: (1, 2), 33: (2, 3)}[h]   # (state for head 0, state for head 1)
    for w in words(N):
        for q in RECS[h].ops:
            r = exc(T, q, w); g = op(h, q)(w); n += 1
            if r[0] == 'halt': ok = g is None
            else: ok = g is not None and trim(g) == r[2] and exitstate[hd(g)] == r[1]
            if not ok:
                bad += 1
                if bad < 4: print('mismatch', h, Q(q), S(w), r, g)
    print('#%d: %d excursions to %d cells, %d mismatches' % (h, n, N, bad))

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    for h in (18, 19, 33): check(h, N)
