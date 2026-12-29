"""How far visits move the value: for each left-entered state, the largest and smallest
val(out) - val(in) over visits that come back, on tails of extent n, for each n up to N.
A bounded column is a counter in near-end-least-significant binary.

dval.py SPEC SIDE N [all]   (all: every word a tail, not the side's tail DFA)
"""
import sys
from cg import Side, S, val, wstr

spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
sd = Side(spec, side)
if len(sys.argv) > 4 or sd.dfa is None:
    sd.dfa = None
tl = sd.tails(N)
for q in sd.lent:
    row = []
    for n in range(1, N + 1):
        ds = []
        for w in tl:
            if len(w) != n:
                continue
            r = sd.visit(q, w)
            if r[0] == 'R':
                ds.append((val(r[2]) - val(w), w, r))
        if ds:
            mx = max(ds)
            mn = min(ds)
            row.append('%d:%d..%d' % (n, mn[0], mx[0]))
    print(S[q], ' '.join(row))
