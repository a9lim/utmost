import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exc import setup
import region
m0, side, N, blocks = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4].split(',')
m, T, closed, qin = setup(m0, side)
random.seed(3); worst = {}; ex = {}
for it in range(N):
    n = random.choice([30, 60, 120, 250])
    s = ''
    while len(s) < n: s += random.choice(blocks)
    w = [int(c) for c in s]; n = len(w)
    for q in qin:
        tape = {i+1: c for i, c in enumerate(w)}; pos = 1; far = 0; qq = q
        while True:
            far = max(far, pos); x = T[qq, tape.get(pos, 0)]
            if x is None: k = 'halt'; break
            tape[pos] = x[0]; pos += x[1]; qq = x[2]
            if pos == 0: k = 'exit'; break
            if pos > n + 40: k = 'closed' if region.in_closed(closed, qq, tape, pos) else 'FAR'; break
        d = far - n
        if k in ('exit', 'halt'):
            if d > worst.get(k, -99): worst[k] = d; ex[k] = ('ABCD'[q], s)
        else: worst[k] = worst.get(k, 0) + 1
print(m0, worst); print(ex)
