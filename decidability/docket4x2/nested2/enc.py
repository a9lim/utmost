"""Encoded words for the A member: slots alternate run/gap starting and ending with a run;
a run r is stored as r, a gap g as g-1. One D visit (macro.py) becomes: p = rightmost run slot
with value >= 2; e_p -= 2; insert 2 right after p; append 1 (the rest shifts by one slot, so
gap values become run values). If e_p hits 0, slots p-1, p, p+1 merge into one gap e_{p-1}+3
(at p = 0 the leading blank absorbs). A gap value 0 (gap of 1 cell) right of p halts."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])

def enc(P):
    out = []
    for j, (g, r) in enumerate(P):
        if j: out.append(g - 1)
        out.append(r)
    return out

def dec(e):
    P = [(None, e[0])]
    for j in range(1, len(e), 2):
        P.append((e[j] + 1, e[j + 1]))
    return P

def estep(e):
    n = len(e)
    p = None
    for j in range(n - 1, -1, -2):
        if e[j] >= 2: p = j; break
    lo = p if p is not None else -1
    for j in range(n - 2, lo, -2):
        if e[j] == 0: return 'H'
    if p is None: return 'C'
    x = e[p] - 2
    rest = e[p + 1:]
    if x > 0:
        return e[:p] + [x, 2] + rest + [1]
    # vanish
    if p == 0:
        return rest + [1]   # the inserted 2 merges with the left blank; rest[0] is now the first run
    return e[:p - 1] + [e[p - 1] + 3] + rest + [1]

if __name__ == '__main__':
    import random
    from macro import step
    rnd = random.Random(5); bad = 0
    for t in range(20000):
        k = rnd.randint(1, 6)
        P = [(None if j == 0 else rnd.randint(1, 7), rnd.randint(1, 7)) for j in range(k)]
        a = step(P); b = estep(enc(P))
        if isinstance(a, str) or isinstance(b, str):
            ok = a == b
        else:
            ok = enc(a) == b
        if not ok:
            bad += 1
            if bad < 5: print(P, a, b)
    print('bad', bad)
