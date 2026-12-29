"""M5's chains (4x2-scounters.md section 4). D(11 x_j): inner call D(x_j); if it returns C with
1 x_{j+1}, the next call is D(11 x_{j+1}) one cell deeper; the chain ends when D(x_j) returns B.
g_j = |D(x_j)| - |x_j| (stripped lengths). Over every word to N cells (every chain met inside
every D call, memoized), report: the g values, the longest chain, the worst partial sum of
g_j - 1, and the pairs (g_j, g_{j+1}) after a g_j >= 2.
usage: m5chain.py N [lang]   (lang no00 restricts the root words)"""
import sys, itertools, collections
sys.setrecursionlimit(100000)
from m5v import strip, hd, F

memo = {}
chains = []

def D(w):
    w = strip(w)
    if w in memo: return memo[w]
    a, w1 = hd(w)
    res = None
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: res = ('H', None)
        else:
            c, w3 = hd(w2)
            if c == 0: res = ('C', strip((1, 1, 1) + w3))
            else:
                r, u = D(w3)
                res = (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    else:
        b, w2 = hd(w1)
        if b == 0: res = ('B', strip((0, 1) + w2))
        else:
            # a chain starts here unless this call is itself a chain step (recorded by the caller)
            res = chain(w2)
    memo[w] = res
    return res

def chain(x0):
    """D(11 x0), unrolled along its chain; records the chain."""
    gs = []; x = x0; outs = []
    while True:
        r, u = D(x)
        if r == 'H':
            res = ('H', None); break
        gs.append(len(u) - len(x))
        if r == 'B':
            res = ('B', strip((0, 1) + u)); break
        assert u and u[0] == 1, (x, u)
        outs.append(1)
        x = u[1:]
        # next: D(11 x) one deeper
    chains.append((x0, tuple(gs), res[0]))
    if res[0] == 'H': return res
    # result of D(11 x0): prefix 1 per C step, flipping the return each time
    r, out = res
    for _ in outs:
        r = F[r]; out = strip((1,) + out)
    return r, out

if __name__ == '__main__':
    N = int(sys.argv[1]); lang = sys.argv[2] if len(sys.argv) > 2 else 'all'
    def no00(n):
        if n == 0: yield (); return
        def rec(p):
            if len(p) == n:
                yield tuple(p); return
            for x in (0, 1):
                if x == 0 and p and p[-1] == 0: continue
                if len(p) == n - 1 and x == 0: continue
                yield from rec(p + [x])
        yield from rec([])
    for n in range(N + 1):
        it = no00(n) if lang == 'no00' else itertools.product((0, 1), repeat=n)
        for w in it:
            D(w)
    gc = collections.Counter(); worst = -99; longest = 0; pairs = collections.Counter(); worstc = None
    for x0, gs, r in chains:
        for g in gs: gc[g] += 1
        longest = max(longest, len(gs))
        s = 0
        cs = gs[:-1] if r == 'B' else gs
        for j, g in enumerate(cs):
            s += g - 1
            if s > worst: worst = s; worstc = (x0, gs)
            if g >= 2: pairs[(g, cs[j + 1] if j + 1 < len(cs) else None)] += 1
    print('chains', len(chains), 'g counts', dict(gc), 'longest', longest)
    print('worst partial sum of g-1:', worst, 'at x0 =', ''.join(map(str, worstc[0])), worstc[1])
    print('pairs after g>=2:', dict(pairs))
