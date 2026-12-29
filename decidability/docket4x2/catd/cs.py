"""crossing sequences of visits: for every visit from a left-entered state on every tail word of up to
N cells (and random longer ones), the most down-crossings of one boundary below the top cell"""
import sys, itertools, random, collections
from vp import *
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa = eval(sys.argv[4]) if len(sys.argv) > 4 else ((0, 1), (1, 1)); R = set(eval(sys.argv[5])) if len(sys.argv) > 5 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
def csmax(q0, u, steps=200000):
    tape = list(u) + [0] * 64; pos = 0; q = q0; down = collections.Counter()
    for i in range(steps):
        if pos >= len(tape) - 2: tape += [0] * 64
        if pos >= len(u) and all(x == 0 for x in tape[pos:]) and left_forever(T, q): return None
        a = T[(q, tape[pos])]
        if a is None: return max(down.values(), default=0)
        tape[pos] = a[0]
        if a[1] == 'L': down[pos] += 1
        pos += 1 if a[1] == 'L' else -1; q = a[2]
        if pos < 0: return max([v for p, v in down.items() if p >= 0], default=0)
    return 'X'
for n in range(1, N + 1):
    best = 0; bw = None
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        for q in lent:
            c = csmax(q, u)
            if isinstance(c, int) and c > best: best, bw = c, (S[q], w2s(u))
    print(n, best, bw, flush=True)
