#!/usr/bin/env python3
"""Iterate S4's block map symbolically (no simulation): r -> T(r) by the parse; report fate and bounce counts."""
import sys, itertools
from collections import Counter
def step(r):
    """r: list (blank beyond). Returns ('ok', r'), ('escape',), ('stuck', rest) for an unparsable remainder."""
    out = []; i = 0
    R = r + [0] * 8
    while True:
        if i >= len(r) + 3 and all(x == 0 for x in R[i:]): return ('escape',)
        w = R[i:i + 3]
        if w == [0, 0, 0]: out += [0, 0, 0]; i += 3; continue
        if w == [0, 1, 0]: out += [1, 0, 0]; i += 3; continue
        if R[i] == 1:
            a = 0
            while i + a < len(R) and R[i + a] == 1: a += 1
            if i + a >= len(r): R = R + [0] * 8
            nxt = R[i + a:i + a + 3]
            if nxt[:2] == [0, 0]:
                out += [1] + [0] * (a - 1) + [1]; i += a + 2
                return ('ok', out + r[i:])
            if nxt == [0, 1, 0]: out += [1] + [0] * (a + 2); i += a + 3; continue
            return ('stuck', R[i:i + a + 3])
        return ('stuck', w)
def trim(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)
def fate(r, cap=10000):
    seen = {}
    r = trim(r); n = 0
    while n < cap:
        if r in seen: return ('cycle', n, len(seen) - seen[r] if False else n - seen[r], r)
        seen[r] = n
        s = step(list(r))
        if s[0] != 'ok': return (s[0], n, s[1] if len(s) > 1 else None)
        r = trim(s[1]); n += 1
    return ('cap', n)
if __name__ == '__main__':
    N = int(sys.argv[1])
    c = Counter(); worst = Counter(); cyc = Counter()
    for n in range(0, N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            if bits and bits[-1] == 0: continue
            f = fate(bits)
            c[f[0]] += 1
            worst[n] = max(worst[n], f[1])
            if f[0] == 'cycle': cyc[f[3]] += 1
            if f[0] == 'stuck': cyc[('stuck',) + tuple(f[2])] += 1
    print(c); print(sorted(worst.items())); print(cyc.most_common(12))
