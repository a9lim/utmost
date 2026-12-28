# Zigzag 5: left visits as equations, checked against simulation. Notes: ../targets/4x2-zigzag5.md
import sys, itertools
sys.setrecursionlimit(100000)
from zigzag5 import T
def hd(w, i=0): return w[i] if i < len(w) else 0
def strip(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)
NEVER = 'N'
def LA(w, fuel=[0]):
    # passes 0s; at the first 1 at depth k: returns (B, 0 v) if k == 0 else (A, 1 0^k v); all-zero: never
    w = strip(w)
    if not w: return NEVER
    k = 0
    while w[k] == 0: k += 1
    if k == 0: return ('B', strip((0,) + w[1:]))
    return ('A', strip((1,) + (0,)*k + w[k+1:]))
def loop0(r):
    while True:
        if r is None or r == NEVER: return r
        s, v = r
        if s == 'B': return ('A', strip((1,) + v))
        r = LA(v)
def loop1(r):
    if r is None or r == NEVER: return r
    s, v = r
    if s == 'A': return ('B', strip((0,) + v))
    return loop0(LC(v))
def LB(w):
    if hd(w) == 0: return ('A', strip((1,) + tuple(w[1:])))
    return loop0(LC(w[1:]))
def LC(w):
    if hd(w) == 1: return None
    return loop1(LD(w[1:]))
def LD(w):
    if hd(w) == 0: return loop1(LB(w[1:]))
    return loop0(LD(w[1:]))
LV = {'A': LA, 'B': LB, 'C': LC, 'D': LD}
def sim(q, w, cap=200000):
    tape = list(w) + [0]*400; pos = 0
    for k in range(cap):
        a = T[(q, tape[pos])]
        if a is None: return None
        tape[pos] = a[0]; pos -= a[1]; q = a[2]
        if pos < 0: return ('ABCD'[q], strip(tape))
        if pos > len(w) + 300: return NEVER
    return NEVER
if __name__ == '__main__':
    bad = 0
    for L in range(0, 12):
        for w in itertools.product((0,1), repeat=L):
            for q in 'ABCD':
                a = sim('ABCD'.index(q), w); b = LV[q](w)
                if a != b:
                    bad += 1
                    if bad < 6: print(q, w, a, b)
    print('disagreements', bad)
