#!/usr/bin/env python3
"""zone.py MACHINE SIDE N A B: during excursions from every entry state on every word up to N
cells, the distinct contents of the frontier zone, cells ext-A+1 .. ext+B (ext the start word's
extent), by word length; and the zone contents seen when the head enters the zone (heavy4)."""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, n, A, B = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
allz, allent = set(), set()
for L in range(A, n + 1):
    zs, ent = set(), set()
    for bits in itertools.product((0, 1), repeat=L):
        if bits[-1] == 0: continue
        for q in qin:
            tape = dict(enumerate(bits, 1)); pos = 1; qq = q; inz = False
            for t in range(10**6):
                z = tuple(tape.get(x, 0) for x in range(L - A + 1, L + B + 1))
                zs.add(z)
                nowin = pos >= L - A + 1
                if nowin and not inz: ent.add((z, 'ABCD'[qq], pos - L))
                inz = nowin
                tr = T[qq, tape.get(pos, 0)]
                if tr is None: break
                wr, d, qq = tr; tape[pos] = wr; pos += d
                if pos == 0: break
    allz |= zs; allent |= ent
    print(L, 'zone contents', len(zs), 'entries', len(ent), 'cumulative', len(allz), len(allent), flush=True)
