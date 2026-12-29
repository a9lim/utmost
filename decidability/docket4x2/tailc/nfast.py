import sys, collections
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
def norm(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)
def row(S, u, d):
    """canonical form of {e : |e| <= d, e u in S} (closed under dropping top cells): a nested tuple"""
    def rec(w, k):
        if k == 0: return ()
        out = []
        for x in (0, 1):
            v = norm((x,) + w)
            out.append(rec(v, k - 1) if v in S else None)
        return tuple(out)
    return rec(u, d)
def nerode_fast(S, L, d, n=2):
    U = sorted((u for u in S if len(u) <= L - d), key=lambda u: (len(u), u))
    ids = {('blank',): 0}; cls = {}
    for u in U:
        key = ('blank',) if u == () else row(S, u, d)
        cls[u] = ids.setdefault(key, len(ids))
    dead = ids.setdefault(None, len(ids))
    tr = {}
    for u in U:
        for x in range(n):
            v = norm((x,) + u)
            if v not in cls:
                if len(v) <= L - d and tr.setdefault((cls[u], x), dead) != dead: return None
                continue
            if tr.setdefault((cls[u], x), cls[v]) != cls[v]: return None
    dfa = tuple(tuple(0 if (a == 0 and x == 0) else dead if a == dead else tr.get((a, x), dead)
                      for x in range(n)) for a in range(len(ids)))
    return dfa, frozenset(a for a in range(len(ids)) if a != dead)
