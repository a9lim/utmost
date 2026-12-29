"""Macro simulation of T18 from G0(X) = A on 0, blank right, left 0 :: X.
Records canonical points (C at u after A4) and growth events; checks round-level claims."""
import random, sys

def runs_of(c, u, r):
    """runs of 1s split by single 0s in cells u+1..r (r = rightmost 1)"""
    out = []; i = u + 1
    while i <= r:
        j = i
        while j <= r and c[j] == 1: j += 1
        out.append(j - i); i = j + 1
    return out

def simulate(X, limit=200000):
    pad = 64
    c = [0] * pad + X + [0] + [0] * pad
    p = pad + len(X) + 1     # head on the blank after the written 0
    q = 'A'
    events = []   # ('canon', delta) or ('grow',)
    steps = 0
    def rightmost():
        for i in range(len(c) - 1, -1, -1):
            if c[i]: return i
        return -1
    def leftmost():
        for i in range(len(c)):
            if c[i]: return i
        return len(c)
    while steps < limit:
        steps += 1
        if p < 4:
            c[:0] = [0] * pad; p += pad
        if p > len(c) - 5:
            c.extend([0] * pad)
        if q == 'C':
            r = rightmost()
            if c[p] == 0:
                if r <= p: return 'escR', events
                c[p+1] ^= 1; p += 2
            elif c[p+1] == 1:
                c[p] = c[p+1] = 0; p -= 1
            else:
                if r <= p: events.append(('grow',))
                c[p+1] = 1; p -= 1; q = 'A'
        else:
            if c[p] == 0:
                if leftmost() > p: return 'escL', events
                c[p] = 1; p -= 1
            elif c[p-1] == 1:
                return 'halt', events
            elif c[p-2] == 1:
                c[p-2], c[p-1], c[p] = 1, 1, 0; p -= 3
            else:
                c[p-2], c[p-1], c[p] = 0, 1, 0; q = 'C'
                r = rightmost()
                events.append(('canon', tuple(runs_of(c, p, r))))
    return 'limit', events

def I_ok(d):
    if not d: return True
    if d[0] < 1: return False
    for j in range(1, len(d)):
        if d[j] == 0 and not (j == 1 and d[0] == 3):
            return False
    return d[-1] >= 1

def level(d):
    if not d: return 0
    L = d[-1]
    if L % 2 == 1: return 2
    if L == 2:
        return 0 if tuple(d) == (3, 2) else 1
    return 0

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
from collections import Counter
stat = Counter(); bad = Counter(); ex = {}
for it in range(N):
    n = random.randint(1, 40)
    dens = random.random()
    X = [1 if random.random() < dens else 0 for _ in range(n)]
    res, ev = simulate(X)
    stat[res] += 1
    g = sum(1 for e in ev if e[0] == 'grow')
    if res == 'halt':
        stat['halt_g%d' % g] += 1
    # round-level checks on canonical points
    prev = None; grown = False
    for e in ev:
        if e[0] == 'grow':
            grown = True; continue
        d = e[1]
        if not I_ok(d):
            bad['I'] += 1; ex.setdefault('I', (X, d))
        if prev is not None:
            lp, ln = level(prev), level(d)
            if grown:
                if not ln < lp and res == 'halt':
                    bad['grow_not_down'] += 1; ex.setdefault('gnd', (X, prev, d, res))
            else:
                if ln > lp:
                    bad['up'] += 1; ex.setdefault('up%d' % len(ex), (X, prev, d, res))
        prev = d; grown = False
    if res == 'halt' and grown and prev is not None and level(prev) == 0:
        bad['grow_then_halt_at0'] += 1; ex.setdefault('gth', (X, prev))
print(dict(stat))
print(dict(bad))
for k, v in list(ex.items())[:12]:
    print(k, v)
