#!/usr/bin/env python3
"""fv.py MACHINE PATTERN CLOSED LEN [K] [--rand N]: visit chains of an exemption, in run lengths.

Every configuration of PATTERN (one free side, `utmost` syntax) with LEN free cells (or N random
ones) is run with `../narrow/fmap.py`'s run (closed set FILE checked at visits) and the K with the
most visits are printed: the free side at each visit, nearest the head first, in run lengths.
Few lane, 4x2-few.md."""
import os
import random
import sys
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'narrow'))
import fmap  # noqa: E402


def rl(w):
    if not w:
        return '()'
    s, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        s.append(f'{w[i]}^{j-i}' if j - i > 1 else w[i])
        i = j
    return ' '.join(s)


def main():
    a = sys.argv[1:]
    m, pat, cf, ln = a[0], a[1], a[2], int(a[3])
    k = int(a[4]) if len(a) > 4 and not a[4].startswith('-') else 10
    rnd = int(a[a.index('--rand') + 1]) if '--rand' in a else 0
    steps = int(os.environ.get('STEPS', '5000'))
    tm = fmap.parse(m)
    p = fmap.Pat(pat)
    closed = [fmap.Pat(l.strip()) for l in open(cf) if l.strip() and not l.startswith('#')]
    if rnd:
        random.seed(1)
        cfgs = []
        for _ in range(rnd):
            q = random.choice(sorted(p.states))
            r = ''.join(random.choice('01') for _ in range(ln))
            tape = {0: int(p.head[0])}
            if p.free == 'L':
                w = r + p.left.replace('.*', '')
                for i, c in enumerate(reversed(w)):
                    tape[-1 - i] = int(c)
                for i, c in enumerate(p.right):
                    tape[1 + i] = int(c)
            else:
                w = p.right.replace('.*', '') + r
                for i, c in enumerate(w):
                    tape[1 + i] = int(c)
                for i, c in enumerate(reversed(p.left)):
                    tape[-1 - i] = int(c)
            cfgs.append((q, tape, 0))
    else:
        cfgs = [c[:3] for c in fmap.starts(p, ln)]
    res = []
    cnt = Counter()
    for q, tape, pos in cfgs:
        w0 = fmap.word_side(tape, pos, p.free)
        r, vis, t, last = fmap.run(tm, [p], q, dict(tape), pos, steps, 1000, closed)
        cnt[(r, len(vis))] += 1
        ws = [w0] + [v[2] for v in vis]
        if p.free == 'L':
            ws = [w[::-1] for w in ws]
        res.append((len(vis), t, r, ws))
    res.sort(key=lambda x: (-x[0], -x[1]))
    print(sorted(cnt.items()))
    for n, t, r, ws in res[:k]:
        print(r, t, ' -> '.join(rl(x.rstrip('0') if p.free == 'R' else x.rstrip('0')) for x in ws))


main()
