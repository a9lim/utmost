#!/usr/bin/env python3
"""calls18.py N: in #18's recursion, every ED call made inside a top excursion (on no-00 words to N
cells): compare the child's word (from its own cell, at call time) with the parent's word."""
import sys
from collections import Counter
sys.setrecursionlimit(10000)
from rec18 import hd, tl, inc
from fx import words, S

LOG = []
def G(u, parent):
    if u is None: return None
    if hd(u) == 0: u2 = (1,) + tl(u)
    else: u2 = ED(u, parent, 'chain')
    if u2 is None: return None
    return (1 - hd(u2),) + u2

def EA(w, parent):
    if hd(w) == 0: return None
    return G(inc(tl(w)), parent)

def ED(w, parent=None, kind='top'):
    # an ED call that is a D *landing* chain: ED(1v) = G(ED v) is D passing a 1; record only
    # calls that are not pass-throughs
    me = (w, kind)
    LOG.append((parent, me))
    if hd(w) == 0: r = EA(tl(w), me)
    else: r = ED(tl(w), me, 'pass')
    return G(r, me)

N = int(sys.argv[1])
c = Counter(); ex = {}
for w in words(N):
    LOG.clear(); ED(w)
    for parent, (cw, kind) in LOG:
        if parent is None or kind != 'chain': continue
        pw = parent[0]
        key = (len(cw) - len(pw))
        c[key] += 1
        ex.setdefault(key, (S(pw), S(cw)))
print(sorted(c.items()))
for k in sorted(ex): print(k, ex[k])
