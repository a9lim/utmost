#!/usr/bin/env python3
"""zoneret.py MACHINE SIDE N A B: in excursions from every entry state on every word up to N
cells, each time the head leaves the frontier zone (cells ext-A+1..ext+B) to the left, the zone
content and exit state, and what follows: the state it comes back in, or the excursion's end
(halt / wall). Is the reply a function of (zone, exit state)? (heavy4)"""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, n, A, B = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
rel = {}
for L in range(A, n + 1):
    for bits in itertools.product((0, 1), repeat=L):
        if bits[-1] == 0: continue
        for q in qin:
            tape = dict(enumerate(bits, 1)); pos = 1; qq = q; pend = None
            first = True
            for t in range(10**6):
                inz = pos >= L - A + 1
                if inz and (pend is not None or first):
                    key = pend if pend is not None else ('START', tuple(tape.get(x, 0) for x in range(L - A + 1, L + B + 1)))
                    rel.setdefault(key, set()).add('ABCD'[qq]); pend = None
                    first = False
                tr = T[qq, tape.get(pos, 0)]
                if tr is None:
                    if pend is not None: rel.setdefault(pend, set()).add('halt')
                    break
                wr, d, qq = tr; tape[pos] = wr; npos = pos + d
                if inz and npos < L - A + 1:
                    pend = (tuple(tape.get(x, 0) for x in range(L - A + 1, L + B + 1)), 'ABCD'[qq])
                pos = npos
                if pos == 0:
                    if pend is not None: rel.setdefault(pend, set()).add('wall')
                    break
multi = {k: v for k, v in rel.items() if len(v - {'halt', 'wall'}) > 1}
print('exit keys', len(rel), 'with >1 return state', len(multi))
for k, v in sorted(rel.items(), key=str)[:60]: print(k, sorted(v))
