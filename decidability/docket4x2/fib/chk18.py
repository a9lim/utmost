"""chk18.py N: the invariants of the #18 termination proof (4x2-heavy-fib.md 2), on every binary
word starting with 1 up to N cells: a returning E_D starts with 1011110 or 0111; 01110 forces
0111011110, as does a word starting 1010 with a result starting 0; at most 2 cells longer, at
most 1 when the result is 0 1^a; and E_D(K ++ S) halts, K = 10111011110."""
import sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__file__))
from rec import *
r = RECS[18]
def st(w):
    return tuple(trim(w))
def starts(w, p): return tuple(w[:len(p)]) == tuple(p)
P1 = (1,0,1,1,1,1,0); P2 = (0,1,1,1); P3 = (0,1,1,1,0); P4 = (0,1,1,1,0,1,1,1,1,0)
N = int(sys.argv[1])
bad = {}
cnt = 0
for L in range(1, N + 1):
    for w in itertools.product((0, 1), repeat=L - 1):
        w = (1,) + w
        w = st(w)
        if len(w) != L: continue
        y = r.ED(w)
        if y is None: continue
        y = st(y); cnt += 1
        ok = True
        if starts(y, P1): pass
        elif starts(y, P2):
            if starts(y, P3) and not starts(y, P4): bad.setdefault('P3', (w, y))
            if starts(w, (1,0,1,0)) and not starts(y, P4): bad.setdefault('1010', (w, y))
        else: bad.setdefault('prefix', (w, y))
        if starts(w, (1,0,1,0)) and starts(y, P1): bad.setdefault('1010->P1 (allowed?)', (w,y))
        if len(y) > len(w) + 2: bad.setdefault('len+2', (w, y))
        if 0 not in y[1:] and len(y) > len(w) + 1: bad.setdefault('len+1', (w, y))
print('A: returning ED on words starting 1, to', N, ':', cnt, 'bad:', {k: (S(a), S(b)) for k, (a, b) in bad.items()})
K = (1,0,1,1,1,0,1,1,1,1,0)
nb = 0; tot = 0
for L in range(0, N - 10):
    for s in itertools.product((0, 1), repeat=L):
        w = st(K + s); tot += 1
        if r.ED(w) is not None: nb += 1
print('B: ED(K++S) halts, S to', N - 11, ':', tot, 'returns:', nb)
