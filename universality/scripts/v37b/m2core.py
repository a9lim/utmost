"""Core generation map for v37b-mean2.md, without cycle detection.

step(qs, cur, pend, ptr) -> (nxt, npend, nptr) or ('halt', index) / ('empty',).
run(qs, groups, tail, p0, ngen) -> list of (ptr mod P, word, tail) and the end.
"""


def step(qs, cur, pend, ptr):
    P = len(qs)
    nxt = []
    npend = pend
    for i, a in enumerate(cur):
        q = qs[ptr % P]
        ptr += 1
        if a > q:
            return ('halt', i)
        x = q - a
        if x >= 1:
            nxt.append(npend)
            nxt.extend([0] * (x - 1))
            npend = 1
        else:
            npend += 1
    if not nxt:
        return ('empty',)
    return nxt, npend, ptr


def run(qs, groups, tail, p0, ngen, cap=200000):
    P = len(qs)
    cur, pend, ptr = list(groups), tail, p0
    out = [(ptr % P, cur, pend)]
    for g in range(1, ngen + 1):
        r = step(qs, cur, pend, ptr)
        if r[0] == 'halt':
            return out, ('halt', g, r[1])
        if r[0] == 'empty':
            return out, ('empty', g)
        cur, pend, ptr = r
        out.append((ptr % P, cur, pend))
        if len(cur) > cap:
            return out, ('cap', g)
    return out, ('run', len(cur))
