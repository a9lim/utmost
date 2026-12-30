import sys, itertools
sys.setrecursionlimit(100000)
# #21 reflected recursion; words are strings over 01, '' = blank (0 forever)
from functools import lru_cache
def hd(v): return (v[0], v[1:]) if v else ('0', '')
def sw(r):
    if r is None: return None
    s, v = r; return ('C' if s == 'B' else 'B', '1' + v)
@lru_cache(None)
def E(X, u):
    x, v = hd(u)
    if X == 'A':
        if x == '0': return None
        return sw(E('B', v))
    if X == 'B':
        if x == '0': return ('C', '1' + v)
        return sw(E('D', v))
    if X == 'D':
        if x == '0':
            if u == '': return None   # E_A(blank) halts
            return sw(E('A', v))
        r = E('B', v)
        if r is None: return None
        if r[0] == 'C': return ('B', '0' + r[1])
        return sw(E('D', r[1]))
def strip(w): return w.rstrip('0')
for n in range(0, 7):
    for bits in itertools.product('01', repeat=n):
        u = ''.join(bits)
        if u and u[-1] == '0': continue
        row = []
        for X in 'ABD':
            r = E(X, u)
            row.append('%s:%s' % (X, 'halt' if r is None else r[0] + ' ' + strip(r[1])))
        print(u.ljust(7), '  '.join(r.ljust(14) for r in row))

def check(N):
    sys.path.insert(0, '.')
    from probe import reflect, parse, excursion
    T = parse(reflect('---0LB_1RC0LD_1RB0RB_0LA1LB'))
    bad = 0; tot = 0
    for n in range(N + 1):
        for bits in itertools.product((0, 1), repeat=n):
            u = ''.join(map(str, bits))
            for X in 'ABD':
                k, q2, w2, t, far = excursion(T, 'ABCD'.index(X), bits)
                r = E(X, u); tot += 1
                if k == 'halt': ok = r is None
                else: ok = r is not None and r[0] == 'ABCD'[q2] and strip(r[1]) == strip(''.join(map(str, w2)))
                if not ok: bad += 1
    print('checked', tot, 'bad', bad)
check(12)
