# Zigzag 6: left-visits as equations (checked against simulation) and the blank walk Phi. Notes: ../targets/4x2-zigzag6.md
import sys, itertools, collections
sys.setrecursionlimit(100000)
from zigzag6 import T
def hd(w, i=0): return w[i] if i < len(w) else 0
def strip(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)
# left-visits, word nearest first; return (exit state 'B'|'D', word) or None (halt)
def LA(w):
    if hd(w) == 0: return None
    r = LB(w[1:])
    if r is None: return None
    s, v = r
    if s == 'D': return ('B', strip((1,) + v))
    r2 = LC(v)
    if r2 is None: return None
    s2, v2 = r2
    if s2 == 'D': return ('B', strip((0,) + v2))
    return ('D', strip((1,) + v2))
def LB(w):
    if hd(w) == 1: return ('D', strip(w))
    r = LC(w[1:])
    if r is None: return None
    s, v = r
    if s == 'D': return ('B', strip((0,) + v))
    return ('D', strip((1,) + v))
def LC(w):
    if hd(w) == 0:
        r = LA(w[1:])
    else:
        r = LC(w[1:])
    if r is None: return None
    s, v = r
    if s == 'D': return ('B', strip((0,) + v))
    return ('D', strip((1,) + v))
def lsim(q, w, cap=10**6):
    tape = list(w) + [0]*50; pos = 0
    for k in range(cap):
        a = T[(q, tape[pos])]
        if a is None: return None
        tape[pos] = a[0]; pos -= a[1]; q = a[2]
        if pos < 0: return ('ABCD'[q], strip(tape))
def Phi(w):
    r = LC(w)
    if r is None: return None
    s, v = r
    return strip((0,) + v) if s == 'D' else strip((1, 1) + v)
if __name__ == '__main__':
    bad = 0
    for L in range(0, 12):
        for w in itertools.product((0,1), repeat=L):
            for q, F in ((0, LA), (1, LB), (2, LC)):
                if lsim(q, w) != F(w): bad += 1
    print('disagreements', bad)
