# #16 A1-walk: tape dict, A1 event at p (tape[p] == 1). Returns ('A', t, q) / ('halt',) / ('closedL',) / ('closedR',)
def nz(t, i): return t.get(i, 0)
def step(t, p):
    t = dict(t)
    assert nz(t, p) == 1
    lo = min([k for k in t if t[k]] + [p]); hi = max([k for k in t if t[k]] + [p])
    if nz(t, p - 1) == 1:
        t[p - 1] = 0; t[p] = 0
        if nz(t, p + 1) == 0:
            t[p + 1] = 1
            q = p - 2
            while q >= lo and nz(t, q) == 0: q -= 1
            if q < lo: return ('closedL', t, None)
            return ('a', t, q)
        if nz(t, p + 2) == 0: return ('b', t, p + 1)
        return ('c', t, p + 2)
    # x = 0: fill
    t[p - 1] = 1; t[p] = 1
    s = p + 1
    while s <= hi and nz(t, s) == 0: t[s] = 1; s += 1
    if s > hi: return ('closedR', t, None)
    t[s] = 0
    if nz(t, s + 1) == 1: return ('halt', t, None)
    if nz(t, s + 2) == 0:
        t[s + 2] = 1
        return ('d', t, s - 1)
    if nz(t, s + 3) == 0: return ('e', t, s + 2)
    return ('f', t, s + 3)
