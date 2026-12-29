"""M5 ---0LB_1RC0LD_1RB0RB_0LA1LB, left visits as a recursion on D alone (4x2-scounters.md
section 4), checked against the machine on every word to N cells in every visit state.

Words are tuples near cell first; blanks beyond. A visit returns (r, word) with r in 'BC',
or 'H' (halt). The recursion:
  B(0w) = (C, 1w)              B(1w) = (~r, 1u)  where (r, u) = D(w)
  A(0w) = halt                 A(1w) = (~r, 1u)  where (r, u) = B(w)
  D(0w) = (~r, 1u)  where (r, u) = A(w)
  D(1w) = (B, 0u) if B(w) = (C, u);  (~r2, 1u2) if B(w) = (B, u) and D(u) = (r2, u2)
and unfolded to D alone:
  D(00w) = halt, D(010w) = (C, 111w), D(011w) = (~r, 111u) with (r, u) = D(w),
  D(10w) = (B, 01w), D(11w) = (B, 01u) if D(w) = (B, u), else (~r2, 1u2), (r2, u2) = D(1u).
  D() = halt.
"""
import sys, itertools
sys.setrecursionlimit(100000)
F = {'B': 'C', 'C': 'B'}

def strip(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)

def hd(w):
    return (w[0], w[1:]) if w else (0, ())

def D(w):
    w = strip(w)
    a, w1 = hd(w)
    if a == 0:
        b, w2 = hd(w1)
        if not w1: return 'H', None          # D() : A on blank halts
        if b == 0: return 'H', None          # D(00w)
        c, w3 = hd(w2)
        if c == 0: return 'C', strip((1, 1, 1) + w3)
        r, u = D(w3)
        if r == 'H': return r, None
        return F[r], strip((1, 1, 1) + u)
    b, w2 = hd(w1)
    if b == 0: return 'B', strip((0, 1) + w2)
    r, u = D(w2)
    if r == 'H': return r, None
    if r == 'B': return 'B', strip((0, 1) + u)
    r2, u2 = D((1,) + u)
    if r2 == 'H': return r2, None
    return F[r2], strip((1,) + u2)

def B(w):
    a, w1 = hd(strip(w))
    if a == 0: return 'C', strip((1,) + w1)
    r, u = D(w1)
    return (r, None) if r == 'H' else (F[r], strip((1,) + u))

def A(w):
    a, w1 = hd(strip(w))
    if a == 0: return 'H', None
    r, u = B(w1)
    return (r, None) if r == 'H' else (F[r], strip((1,) + u))

SPEC = '---0LB_1RC0LD_1RB0RB_0LA1LB'

def sim(q, w, fuel=10**6):
    T = {}
    for i, row in enumerate(SPEC.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[(i, s)] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'L' else -1, ord(c[2]) - 65)
    t = list(w) + [0] * 64; p = 0; q = 'ABCD'.index(q)
    for _ in range(fuel):
        if p >= len(t) - 2: t += [0] * 64
        a = T[(q, t[p])]
        if a is None: return 'H', None
        x, d, q = a; t[p] = x; p += d
        if p < 0: return 'ABCD'[q], strip(t)
    return '?', None

if __name__ == '__main__':
    N = int(sys.argv[1]); bad = 0; tot = 0
    for n in range(N + 1):
        for w in itertools.product((0, 1), repeat=n):
            for q, f in (('A', A), ('B', B), ('D', D)):
                tot += 1
                if f(w) != sim(q, w):
                    bad += 1
                    if bad < 5: print(q, w, f(w), sim(q, w))
    print('visits', tot, 'mismatches', bad)
