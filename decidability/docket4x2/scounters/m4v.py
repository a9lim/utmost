"""M4 0LA1LB_1RC0LA_1RB0RD_0RB---, left visits as a recursion on A alone (4x2-scounters.md
section 7), checked against the machine; then its nested calls.

Cell 0 receiving a return r: psi(B) = (C, 1), psi(C) = (B, 1), psi(D) = (B, 0).
  B(0w) = (C, 1w)   B(1w) = psi A(w)   B() = (C, 1)
  A(0w) = psi A(w)  A() = escape (A runs over the far blank)
  A(1w) = psi A(u) if B(w) = (B, u);  (D, 0u) if B(w) = (C, u)   (B never returns D)
and unfolded:
  A(10w) = (D, 01w)   A(1) = (D, 01)
  A(11w) = (D, 01u) if A(w) = (B, u);  psi A(1u) if A(w) = (C, u);  psi psi A(u) if A(w) = (D, u)
usage: m4v.py N        (check to N cells, then chain statistics over no-000 words to N)"""
import sys, itertools, collections
sys.setrecursionlimit(100000)
PSI = {'B': ('C', 1), 'C': ('B', 1), 'D': ('B', 0)}

def strip(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)

def hd(w): return (w[0], w[1:]) if w else (0, ())

def psi(res):
    r, u = res
    if r in 'EH?': return res
    s, b = PSI[r]
    return s, strip((b,) + u)

EDGES = []
DEPTH = [0]
def A(w, rec=False):
    DEPTH[0] += 1
    try:
        if DEPTH[0] > 400: return ('?', None)   # the visit goes on (a glider: 11001 -> period 11)
        return A1(strip(w), rec)
    finally:
        DEPTH[0] -= 1
def A1(w, rec):
    if not w: return ('E', None)
    a, w1 = hd(w)
    if a == 0: return psi(A(w1, rec))
    b, w2 = hd(w1)
    if b == 0: return ('D', strip((0, 1) + w2))
    r, u = A(w2, rec)
    if r in 'EH?': return r, None
    if r == 'B': return ('D', strip((0, 1) + u))
    if r == 'C':
        if rec: EDGES.append((w, strip((1,) + u), 'C', len(u) - len(w2)))
        return psi(A((1,) + u, rec))
    if rec: EDGES.append((w, u, 'D', len(u) - len(w2)))
    return psi(psi(A(u, rec)))

def B(w):
    w = strip(w)
    a, w1 = hd(w)
    if a == 0: return ('C', strip((1,) + w1))
    return psi(A(w1))

SPEC = '0LA1LB_1RC0LA_1RB0RD_0RB---'
def sim(q, w, fuel=10 ** 6):
    T = {}
    for i, row in enumerate(SPEC.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[(i, s)] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'L' else -1, ord(c[2]) - 65)
    t = list(w) + [0] * 64; p = 0; q = 'ABCD'.index(q); ext = len(w)
    for _ in range(fuel):
        if p > len(w) + 300: return '?', None
        if p >= len(t) - 2: t += [0] * 64
        if p >= len(strip(t)) and q == 0: return 'E', None
        a = T[(q, t[p])]
        if a is None: return 'H', None
        x, d, q = a; t[p] = x; p += d
        if p < 0: return 'ABCD'[q], strip(t)
    return '?', None

if __name__ == '__main__':
    N = int(sys.argv[1]); bad = 0; tot = 0
    for n in range(min(N, 13) + 1):
        for w in itertools.product((0, 1), repeat=n):
            for q, f in (('A', A), ('B', B)):
                tot += 1
                if f(w) != sim(q, w):
                    bad += 1
                    if bad < 5: print(q, w, f(w), sim(q, w))
    print('visits', tot, 'mismatches', bad)
    # the two nested edges of A(11w): to A(1u) (inner returned C) and to A(u) (inner returned D)
    for n in range(N + 1):
        for w in itertools.product((0, 1), repeat=n):
            if n and w[-1] == 0: continue
            if '000' in ''.join(map(str, w)): continue
            A(w, True)
    c = collections.Counter(); worst = {}
    for p, ch, kind, g in EDGES:
        d = len(ch) - len(p)
        c[(kind, g, d)] += 1
        if d >= 0 and (kind, d) not in worst: worst[(kind, d)] = (''.join(map(str, p)), ''.join(map(str, ch)))
    for k in sorted(c): print('nested edge %s inner growth %d: child - parent length %+d : %d' % (k[0], k[1], k[2], c[k]))
    for k, e in worst.items(): print('  not shorter:', k, e)
