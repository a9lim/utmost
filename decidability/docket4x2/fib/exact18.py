"""exact18.py N: #18's recursion on exact lists (no trimming), checking two clauses of H18.lean: A's clause for a blank x1, and outc (E_D(10101 W) is bad or 1011110 T with T smaller), on every word to N cells."""
import sys, itertools
sys.setrecursionlimit(100000)
def hd(u): return u[0] if u else 0
def flip(v): return (1 - hd(v),) + v
def inc(u):
    if not u: return (1,)
    if u[0] == 0: return (1,) + u[1:]
    return flip(inc(u[1:]))
def G(o):
    if o is None: return None
    if hd(o) == 0: return (0, 1) + o[1:]
    r = ED(o)
    return None if r is None else flip(r)
memo = {}
def EA(u):
    if hd(u) == 0: return None
    return G(inc(u[1:]))
def ED(u):
    if u in memo: return memo[u]
    if hd(u) == 0: r = G(EA(u[1:]))
    else: r = G(ED(u[1:]))
    memo[u] = r; return r
def lead(u):
    c = 0
    while c < len(u) and u[c] == 1: c += 1
    return c
def rank(u):
    c = lead(u)
    if c == 2: return 1
    if c % 2 == 0 and c >= 4: return 2
    return 3
P1 = (1,0,1,1,1,1,0); P4 = (0,1,1,1,0,1,1,1,1,0); K = (1,0,1,1,1,0,1,1,1,1,0); Hh = (1,1,0,1,1,1,1,1,0)
def z1(W): return (1,0,1,0,1) + W
N = int(sys.argv[1])
bad = {}
# Good x1=[] clause
for L in range(1, N + 1):
    for w in itertools.product((0, 1), repeat=L - 1):
        w = (1,) + w
        r = ED(w)
        if r is None or hd(r) == 1: continue
        a = lead(r[1:]); x1 = r[1 + a:]
        if x1 == ():
            if not (len(r) <= len(w) or (len(r) == len(w) + 1 and w == (1,) * lead(w) + (0, 1, 1))):
                bad.setdefault('x1nil', (w, r))
# outcome
cnt = {}
for L in range(0, N - 4):
    for W in itertools.product((0, 1), repeat=L):
        o = ED(z1(W))
        if o is None: cnt['none'] = cnt.get('none', 0) + 1; continue
        if o[:10] == P4:
            if ED(K + o[10:]) is not None: bad.setdefault('P4', (W, o))
            cnt['P4'] = cnt.get('P4', 0) + 1; continue
        if o[:7] == P1:
            T = o[7:]
            ok = len(T) < len(W) or (len(T) == len(W) and (rank(T) < rank(W) or T[:9] == Hh))
            if not ok: bad.setdefault('shr', (W, o))
            cnt['P1'] = cnt.get('P1', 0) + 1; continue
        bad.setdefault('other', (W, o))
print(N, cnt, bad)
print('sample', ED((1,0,1,1,0,1)), ED((1,1,0,1,1)), ED(K), len(memo))
