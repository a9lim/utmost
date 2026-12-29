"""longest crossing sequence (downward crossings of one boundary) of visits on tails, by length"""
import sys, collections
from vis import *
from surv import D as DF
spec, side, n0, n1 = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
dfa, R = DF[(spec, side)]; R = set(R); T2, m, lent, lf = M = mach(spec, side)
for n in range(n0, n1 + 1):
    best = 0; outc = collections.Counter(); ex = None
    for u in wordsR(n, dfa, R):
        for q0 in lent:
            tape = list(u) + [0] * 8; ext = len(u); pos = 0; q = q0; down = collections.Counter(); res = '?'
            for _ in range(100000):
                if pos >= ext and lf[q]: res = 'E'; break
                if pos >= len(tape) - 1: tape += [0] * 64
                a = T2[q * 2 + tape[pos]]
                if a is None: res = 'H'; break
                w, d, q2 = a; tape[pos] = w
                if w and pos >= ext: ext = pos + 1
                if d == 1: down[pos] += 1
                pos += d; q = q2
                if pos < 0: res = 'R'; break
            outc[res] += 1
            c = max((v for p, v in down.items() if p >= 1), default=0)
            if c > best: best = c; ex = (S[q0], ''.join(map(str, u)))
    print(n, 'cs', best, ex, dict(outc), flush=True)
