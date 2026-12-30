#!/usr/bin/env python3
"""subexc.py MACHINE SIDE N [K]: excursions from every no-00 word w up to N cells, cut at the
boundary after the first K cells (default: the first token, 1 or 01): the sequence of
(state entering the rest, word length of the rest at entry) and (state on return) (heavy4).
Prints the distinct patterns of (entry state, token) -> sequence of sub-excursion entry states,
the largest number of sub-excursions, and whether a sub-excursion ever starts on a rest longer
than the original rest."""
import sys
sys.path.insert(0, '.')
from probe import reflect, parse, words
from collections import Counter, defaultdict
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
pats = defaultdict(Counter); maxsub = 0; longer = Counter()
for w in words(n):
    if not w: continue
    k = 1 if w[0] == 1 else 2
    if len(w) < k: continue
    for q0 in qin:
        tape = {i+1: c for i, c in enumerate(w)}; pos = 1; q = q0; seq = []; inside = False
        rest0 = len(w) - k
        for t in range(200000):
            tr = T[q, tape.get(pos, 0)]
            if tr is None: seq.append('H'); break
            wr, d, q = tr; tape[pos] = wr; pos += d
            if pos == 0: seq.append('X'); break
            if pos == k + 1 and d > 0:
                hi = max([c for c, v in tape.items() if v] + [k])
                rl = hi - k
                seq.append('>' + 'ABCD'[q])
                if rl > rest0: longer[('ABCD'[q0], k)] += 1
            if pos == k and d < 0:
                seq.append('<' + 'ABCD'[q])
        nsub = sum(1 for s in seq if s.startswith('>'))
        maxsub = max(maxsub, nsub)
        pats['ABCD'[q0] + ' ' + ''.join(map(str, w[:k]))][' '.join(seq)] += 1
for key in sorted(pats):
    print(key, dict(pats[key]))
print('max sub-excursions', maxsub, 'rest longer at a later entry', dict(longer))
