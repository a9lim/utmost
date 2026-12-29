#!/usr/bin/env python3
"""S3: from R_j V (C at the right frontier, nearest first), the next C visit. If it is R_{j+1} V', align absolutely and
extract the minimal near rewrite V = x s -> V' = y s. Groups words by rule."""
import sys, itertools
from collections import Counter, defaultdict
from s3map import nextC, show
def rule(V, j=3):
    R = [1, 1, 1, 1, 0] + [1, 1, 0] * j
    u = R + V
    r = nextC(u)
    if r[0] != 'ok': return r[0]
    up, sh = r[1], r[2]
    f = show(up)
    if not f.startswith('R%d|' % (j + 1)): return 'other'
    Vp = up[len(R) + 3:]
    # absolute: V cell i at -(len(R)+1+i); V' cell i at sh-(len(R)+4+i)
    old = {-(len(R) + 1 + i): x for i, x in enumerate(V)}
    new = {sh - (len(R) + 4 + i): x for i, x in enumerate(Vp)}
    allp = list(old) + list(new)
    p = min(allp + [-(len(R) + 1)]) - 1
    top_old = -(len(R) + 1); top_new = sh - (len(R) + 4)
    while p < min(top_old, top_new) and old.get(p, 0) == new.get(p, 0): p += 1
    x = [old.get(q, 0) for q in range(top_old, p - 1, -1)]
    y = [new.get(q, 0) for q in range(top_new, p - 1, -1)]
    return (tuple(x), tuple(y))
if __name__ == '__main__':
    N = int(sys.argv[1])
    rules = defaultdict(list); outs = Counter()
    for n in range(0, N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            V = list(bits)
            if V and V[-1] == 0: continue
            res = rule(V)
            if isinstance(res, str): outs[res] += 1; continue
            outs['ok'] += 1
            rules[res].append(''.join(map(str, V)))
    print(outs, len(rules), 'rules')
    for (x, y), vs in sorted(rules.items(), key=lambda kv: (len(kv[0][0]), kv[0])):
        print('%-14s -> %-14s %4d e.g. %s' % (''.join(map(str, x)) or '-', ''.join(map(str, y)) or '-', len(vs), min(vs, key=len) or '-'))
