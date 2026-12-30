#!/usr/bin/env python3
"""srsrun.py SRS MACHINE SIDE N: check a macro SRS (one marker) against the wall machine's
excursions on every word up to N cells and every entry state (heavy4). Words W q w E; the
SRS is run leftmost-first; exit words compared."""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse, excursion
rules = []
for line in open(sys.argv[1]):
    line = line.split('#')[0].strip()
    if not line: continue
    l, r = line.split('->'); rules.append((l.split(), r.split()))
m, side, n = sys.argv[2], sys.argv[3], int(sys.argv[4])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def rewrite(s):
    steps = 0
    while True:
        for i in range(len(s)):
            for l, r in rules:
                if s[i:i+len(l)] == l:
                    s = s[:i] + r + s[i+len(l):]; steps += 1; break
            else: continue
            break
        else: return s, steps
bad = 0; tot = 0; mx = 0
for L in range(n + 1):
    for bits in itertools.product('01', repeat=L):
        w = ''.join(bits)
        if w and w[-1] == '0': continue
        for q in qin:
            k, q2, w2, t, far = excursion(T, q, tuple(int(c) for c in w))
            s, st = rewrite(['W', 'ABCD'[q]] + list(w) + ['E'])
            mx = max(mx, st); tot += 1
            if k == 'halt': ok = 'H' in s
            else:
                ok = 'X' in s and ''.join(c for c in s if c in '01').rstrip('0') == ''.join(map(str, w2))
            if not ok:
                bad += 1
                if bad < 5: print('mismatch', 'ABCD'[q], w, k, w2, ' '.join(s))
print('checked', tot, 'bad', bad, 'max macro steps', mx)
