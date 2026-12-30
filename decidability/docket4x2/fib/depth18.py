#!/usr/bin/env python3
"""depth18.py N: #18's recursion with call records: for each top call (ED, EA on every no-00 word to
N cells), the deepest nesting of ED calls, and whether some nested ED call runs on a word longer
than its parent's word (measured from the call's own cell)."""
import sys
sys.setrecursionlimit(10000)
from rec18 import hd, tl, inc
from fx import words, S

stats = {'calls': 0, 'longer': 0, 'maxd': 0}

def G(u, d):
    if u is None: return None
    if hd(u) == 0: u2 = (1,) + tl(u)
    else: u2 = ED(u, d + 1)
    if u2 is None: return None
    return (1 - hd(u2),) + u2

def EA(w, d):
    if hd(w) == 0: return None
    return G(inc(tl(w)), d)

def ED(w, d):
    stats['calls'] += 1; stats['maxd'] = max(stats['maxd'], d)
    if hd(w) == 0: r = EA(tl(w), d)
    else: r = ED(tl(w), d + 1)
    return G(r, d)

N = int(sys.argv[1])
for L in range(N + 1):
    md = 0
    for w in words(L):
        if len(w) != L: continue
        for f in (ED, EA):
            stats['maxd'] = 0
            f(w, 0)
            md = max(md, stats['maxd'])
    print(L, 'max ED nesting', md)
