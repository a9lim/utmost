"""Big-step form of the A member's shift rule (enc.py), from a consult with Gemini (neon),
2026-12-29, checked here independently.

state(D) = [d0, 1, d1, 1, ..., 1, d_{m-1}] (gaps all 1, i.e. two cells; runs D), never halts.
F(D) = (M, D'): its run closes after M left-vanish steps (p = 0, e_0 = 2) with gaps D', trailing
1s trimmed.  G(r, g, D) is the run from [r, g] ++ closed(D)."""
import sys
sys.setrecursionlimit(100000)
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from enc import estep

def state(D):
    if not D: return [1]
    out = [D[0]]
    for d in D[1:]: out += [1, d]
    return out

def trim1(D):
    D = list(D)
    while D and D[-1] == 1: D.pop()
    return tuple(D)

def direct(D, cap=10**6):
    """run estep from state(D); return (M, gaps trimmed) or None"""
    e = state(D); M = 0; n = 0
    while n < cap:
        p = None
        for j in range(len(e) - 1, -1, -2):
            if e[j] >= 2: p = j; break
        if p == 0 and e[0] == 2: M += 1
        r = estep(e)
        if r == 'C':
            assert all(e[j] == 1 for j in range(0, len(e), 2))
            return M, trim1(e[1::2])
        if r == 'H': raise AssertionError(('halt', D))
        e = r; n += 1
    return None

def F(D):
    if not D: return 0, ()
    a, rest = D[0], D[1:]
    m, D1 = F(rest)
    return G(a, 1 + 3 * m, D1)

def G(r, g, D):
    while True:
        if r == 1: return 0, trim1((g,) + D)
        m, D1 = F((g,) + D)
        if r == 2: return 1 + m, D1
        r, g, D = r - 2, 2 + 3 * m, D1

if __name__ == '__main__':
    import random
    rnd = random.Random(11); bad = 0; n = 0
    for t in range(4000):
        D = tuple(rnd.choice([1, 1, 2, 2, 3, 4, 5, 6, 7, 8]) for _ in range(rnd.randint(0, 5)))
        d = direct(D, cap=200000)
        if d is None: continue
        n += 1
        if F(D) != d:
            bad += 1
            if bad < 5: print(D, F(D), d)
    print('F vs estep: checked', n, 'bad', bad)
