"""Check the macro potential (lam, |u|, Cv) at B0 moments of T21 on real runs."""
import sys, random
sys.path.insert(0,'.')
import t21macro as M
from collections import Counter
CC = int(sys.argv[3]) if len(sys.argv) > 3 else 1

def uword(tape, h):
    t = M.top(tape)
    if t is None or t <= h: return []
    return [tape.get(i, 0) for i in range(h + 1, t + 1)]

def lam(u):
    n = len(u); g = lambda i: u[i] if i < n else 0
    pos = 0; acc = 0
    while pos < n:
        a, b = g(pos), g(pos + 1)
        if a == b: pos += 2; continue
        if a == 0:  # 01: eat token 0 1^l 0
            l = 0
            while g(pos + 1 + l) == 1: l += 1
            acc += 1; pos = pos + l + 2; continue
        return acc + (n - pos) + CC
    return acc

def cv(u):
    n = len(u); g = lambda i: u[i] if i < n else 0
    v = 0; i = 0; p = 0
    while i < n:
        a, b = g(i), g(i + 1)
        if a != b: break
        v += (1 - a) << p; p += 1; i += 2
    return v

def phi(tape, h):
    u = uword(tape, h)
    return (lam(u), len(u), cv(u))

def check(tape, q, pos, steps=200000, ex=None):
    # run real machine; at each B0 moment compute phi; compare with previous
    T = M.T
    prev = None; bad = 0; n = 0
    while n < steps:
        s = tape.get(pos, 0)
        if q == 1 and s == 0:
            r, clean = M.region(tape, pos)
            if clean: return 'A', bad
            cur = phi(tape, pos)
            if prev is not None and not (cur < prev[0]):
                bad += 1
                if ex is not None and len(ex) < 20: ex.append((prev, cur, M.show(prev[2], prev[1]), M.show(tape, pos)))
            prev = (cur, pos, dict(tape))
        a = T[q, s]
        if a is None: return 'halt', bad
        w, d, q2 = a
        tape[pos] = w; pos += d; q = q2; n += 1
    return 'open', bad

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]))
    out = Counter(); ex = []
    for k in range(int(sys.argv[2])):
        sp = rng.randint(4, 40)
        cells = [rng.randint(0, 1) for _ in range(sp)]
        q = rng.randrange(4); p = rng.randrange(sp)
        tape = dict(enumerate(cells))
        o, bad = check(tape, q, p, ex=ex)
        out[(o, bad > 0)] += 1
    print(out)
    for e in ex[:20]: print(e[0][0], '->', e[1], '  ', e[2], '->', e[3])
