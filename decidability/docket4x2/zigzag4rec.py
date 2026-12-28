# Zigzag 4 (---1LB_1LC0LB_1RD0LA_0RD1RC): visits as recursive equations, checked against simulation. Notes: ../targets/4x2-zigzag4.md
import sys, itertools
sys.setrecursionlimit(100000)
from zigzag4 import T

def visit(q, w, cap=10**6):
    tape = list(w); pos = 0
    for k in range(cap):
        if pos == len(tape): tape.append(0)
        a = T[(q, tape[pos])]
        if a is None: return None
        tape[pos] = a[0]; pos += -a[1]; q = a[2]
        if pos < 0: return ('ABCD'[q], strip(tape))
    raise RuntimeError
def strip(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)

H = None
pairs = []
def hd(u, i=0): return u[i] if i < len(u) else 0
def tl(u, i=1): return u[i:]
def f(u):
    """V_A on 1::u -> (state, word replacing 1::u) or None"""
    if hd(u) == 1:
        r = VB((1,) + tl(u))
        if r is None: return None
        return ('C', strip((1,) + r[1]))
    if hd(u, 1) == 0:   # 0 0 v'
        r = f((1,) + tl(u, 2))
        if r is None: return None
        return ('D', strip((1,) + r[1]))
    if hd(u, 2) == 0:   # 0 1 0
        return None
    v = tl(u, 3)
    r1 = f(v)
    if r1 is None: return None
    c, w = r1
    arg = strip(((1,) if c == 'C' else (0,)) + w)
    pairs.append((strip(u), arg))
    r2 = f(arg)
    if r2 is None: return None
    c2, w2 = r2
    return ('D', strip(((1,) if c2 == 'C' else (0,)) + w2))
def VB(u):
    if hd(u) == 0:
        r = VC(tl(u))
        if r is None: return None
        return ('C', strip((1,) + r))
    r = VB(tl(u))
    if r is None: return None
    return ('D', strip(((1,) if r[0] == 'C' else (0,)) + r[1]))
def VC(u):
    if hd(u) == 0: return strip((1,) + tl(u))
    if hd(u, 1) == 0: return None
    r = f(tl(u, 2))
    if r is None: return None
    return strip(((1,) if r[0] == 'C' else (0,)) + r[1])
def VA(u):
    if hd(u) == 0: return None
    return f(tl(u))

if __name__ == '__main__':
    bad = 0
    for L in range(0, 13):
        for u in itertools.product((0, 1), repeat=L):
            for q, F in (('A', VA), ('B', VB), ('C', lambda u: ('D', VC(u)) if VC(u) is not None else None)):
                a = visit('ABC'.index(q), u)
                b = F(u)
                if a != b:
                    bad += 1
                    if bad < 5: print(q, u, a, b)
    print('disagreements', bad)
