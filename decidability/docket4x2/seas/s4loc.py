#!/usr/bin/env python3
"""S4: B at the right frontier, word 1 0^a r (nearest first). Next B visit: 1 0^(a+3) r'. Align absolutely and report
the minimal rewrite: the near cells of r that changed (r = x s, r' = y s with s the common far part)."""
import sys, itertools
from collections import Counter, defaultdict
from sim import parse
T = parse('0LB---_1LC1LB_1RD1LA_1RB0RD')
def nextB(w, cap=200000):
    tape = {-(i + 1): x for i, x in enumerate(w)}
    q, pos = 1, 0; lo = -len(w)
    for t in range(cap):
        s = tape.get(pos, 0)
        if t > 0 and q == 1 and s == 0:
            nz = [k for k, v in tape.items() if v]
            if not nz or pos > max(nz):
                return ('ok', tape, pos, t)
        a = T[(q, s)]
        if a is None: return ('halt', t + 1)
        if pos < lo - 40: return ('escape', t)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return ('fuel',)
def rule(r, a=4):
    w = [1] + [0] * a + r
    res = nextB(w)
    if res[0] != 'ok': return res[0]
    tape, pos, t = res[1], res[2], res[3]
    nz = [k for k, v in tape.items() if v]
    lo = min(nz + [-len(w)])
    new = [tape.get(pos - 1 - i, 0) for i in range(pos - lo)]
    assert new[:a + 4] == [1] + [0] * (a + 3), (r, new)
    rp = new[a + 4:]
    # absolute positions: r cell i at -(a+2+i); r' cell i at pos-(a+5+i)
    old = {-(a + 2 + i): x for i, x in enumerate(r)}
    nw = {pos - (a + 5 + i): x for i, x in enumerate(rp)}
    p = min(list(old) + list(nw) + [-(a + 2)]) - 1
    while p < 0 and old.get(p, 0) == nw.get(p, 0) and p < max(list(old) + list(nw) + [p]): p += 1
    # changed region: positions >= p
    x = [old.get(q, 0) for q in range(-(a + 2), p - 1, -1)]
    y = [nw.get(q, 0) for q in range(pos - (a + 5), p - 1, -1)]
    return (tuple(x), tuple(y), pos, t)
if __name__ == '__main__':
    N = int(sys.argv[1])
    rules = defaultdict(set); outs = Counter()
    for n in range(0, N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            r = list(bits)
            if r and r[-1] == 0: continue
            res = rule(r)
            if isinstance(res, str):
                outs[res] += 1
                continue
            x, y, pos, t = res
            rules[(x, y, pos)].add(''.join(map(str, r)))
            outs['ok'] += 1
    print(outs)
    for (x, y, pos), rs in sorted(rules.items(), key=lambda kv: (len(kv[0][0]), kv[0])):
        print('%-12s -> %-12s shift %d  (%d words, e.g. %s)' % (''.join(map(str, x)) or '-', ''.join(map(str, y)) or '-', pos, len(rs), min(rs, key=len)))
