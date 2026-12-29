"""Trace M5's D recursion (m5v.py) on one word, printing every D call with its depth and the
result, words near cell first. usage: m5trace.py WORD (near first) [maxlines]"""
import sys
sys.setrecursionlimit(10000)
from m5v import strip, hd, F
out = []
def s(w): return ''.join(map(str, w)) if w is not None else '-'
def D(w, d):
    w = strip(w)
    idx = len(out); out.append(None)
    a, w1 = hd(w)
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: res = ('H', None)
        else:
            c, w3 = hd(w2)
            if c == 0: res = ('C', strip((1, 1, 1) + w3))
            else:
                r, u = D(w3, d + 3)
                res = (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    else:
        b, w2 = hd(w1)
        if b == 0: res = ('B', strip((0, 1) + w2))
        else:
            r, u = D(w2, d + 2)
            if r == 'H': res = ('H', None)
            elif r == 'B': res = ('B', strip((0, 1) + u))
            else:
                r2, u2 = D((1,) + u, d + 1)
                res = (r2, None) if r2 == 'H' else (F[r2], strip((1,) + u2))
    out[idx] = '%s%s  -> %s %s   (end %d -> %s)' % (' ' * d, s(w), res[0], s(res[1]), d + len(w), d + len(res[1]) if res[1] is not None else '-')
    return res
w = tuple(int(c) for c in sys.argv[1])
D(w, 0)
for l in out[:int(sys.argv[2]) if len(sys.argv) > 2 else 200]: print(l)
