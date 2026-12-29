"""General fold model: letters m in N (unit P(m), m = 0 is T2), runs R_v of any length."""
import sys
sys.setrecursionlimit(1000000)
HALT, INF = 'H', 'I'
INFTY = 10**9   # separator "blank end"

def one1(q, s):
    if q in (HALT, INF): return q
    U, D = q
    if D is None:
        return INF if s >= INFTY else (U, s)
    if s >= 2: return HALT
    return (U + (D,), None)

memo = {}
def F(W):
    W = tuple(W); k = 0
    while k < len(W) and W[k] == 0: k += 1
    S = W[k:]
    if S in memo: r = memo[S]
    else:
        q = ((), None)
        for m in S:
            q = R(m + 2, 1, q)
            if q in (HALT, INF): break
        memo[S] = r = q
    if r in (HALT, INF): return r
    return ((0,) * k + r[0], r[1])

def Rp(w, s, X):
    """after a turn leaving w cells of the run (sep s after it), X = F(...) result"""
    if X in (HALT, INF): return X
    if w == 0: return one1(X, 1 + s)
    return R(w, s, one1(X, 1))

def R(v, s, q):
    """process a run of v ones followed by s blanks, from state q"""
    if q in (HALT, INF): return q
    U, D = q
    while True:
        if v == 1: return one1(q, s)
        if D is None:
            if v == 2: return HALT if s >= 2 else (U + (0,), None)
            X = F(U + (0,)); w = v - 3
        else:
            X = F(U + (D,)); w = v - 2
        if X in (HALT, INF): return X
        if w == 0: return one1(X, 1 + s)
        q = one1(X, 1)
        if q in (HALT, INF): return q
        U, D = q; v = w

def top(runs):
    """runs: list of (r, s) nearest first after the token, last s None. -> 'H' or 'I'"""
    q = ((), None)
    if runs and runs[0][0] == 0: return HALT
    for r, s in runs:
        q = R(r, INFTY if s is None else s, q)
        if q in (HALT, INF): return q
    assert not runs, q
    return HALT
