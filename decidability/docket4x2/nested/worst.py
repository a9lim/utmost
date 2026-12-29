"""For each left word of length <= L and each state, run from (left, state, blank, blank right)
and count right-frontier visits until halt/closed/cap. Print the worst few.
usage: worst.py MACHINE L"""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from frontier import parse

def visits(T, left, state, cap=200000):
    tape = {}
    for i, ch in enumerate(reversed(left)):
        tape[-1 - i] = int(ch)
    pos, q, steps, v = 0, state, 0, 0
    hi = 0; lo = -len(left)
    while steps < cap:
        s = tape.get(pos, 0)
        if s == 0 and pos >= hi:
            v += 1
        a = T[(q, s)]
        if a is None: return v, 'H', steps
        w, d, nq = a
        tape[pos] = w
        if w: hi = max(hi, pos); lo = min(lo, pos)
        pos += 1 if d == 'R' else -1
        q = nq; steps += 1
        if pos > hi and tape.get(pos, 0) == 0: pass
        if q == 0 and pos < lo and tape.get(pos, 0) == 0: return v, 'C', steps
    return v, 'CAP', steps

m, L = sys.argv[1], int(sys.argv[2])
T = parse(m)
res = []
for n in range(L + 1):
    for bits in itertools.product('01', repeat=n):
        w = ''.join(bits)
        for q in range(4):
            v, o, st = visits(T, w, q)
            res.append((v, st, o, 'ABCD'[q], w))
res.sort(reverse=True)
for r in res[:12]: print(*r)
from collections import Counter
print(Counter(r[2] for r in res))
