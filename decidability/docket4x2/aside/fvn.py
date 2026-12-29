"""fvn.py SPEC SIDE CLOSED L TRIALS CAP: visits to the frontier outside N per run, over all runs
(until halt, entering N, or CAP), random starts of span L. Prints the distribution and the max."""
import sys, random
from collections import Counter
from tm import parse
from inset import load, member
spec, side, cl, L, NT, CAP = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
T = parse(spec); P = load(cl); random.seed(11)
hist = Counter(); best = (0, None)
for tr in range(NT):
    tape = {i: random.randint(0, 1) for i in range(L)}; q = random.randrange(4); pos = random.randrange(L)
    start = (q, dict(tape), pos)
    lo, hi = 0, L - 1; v = 0; t = 0; fate = 'cap'
    nzL = sum(tape.values())
    while t < CAP:
        x = tape.get(pos, 0)
        if x == 0:
            if side == 'R': fr = all(tape.get(i, 0) == 0 for i in range(pos + 1, hi + 1))
            else: fr = all(tape.get(i, 0) == 0 for i in range(lo, pos))
            if fr:
                if member(P, q, tape, pos): fate = 'N'; break
                v += 1
        if t % 200 == 0 and member(P, q, tape, pos): fate = 'N'; break
        a = T[(q, x)]
        if a is None: fate = 'H'; break
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2; t += 1
        lo = min(lo, pos); hi = max(hi, pos)
    hist[(fate, v)] += 1
    if v > best[0]: best = (v, start, fate)
print(sorted(hist.items()))
q, tape, pos = best[1]
print('max', best[0], best[2], 'ABCD'[q], ''.join(('[%d]' % tape[i]) if i == pos else str(tape[i]) for i in range(L)))
