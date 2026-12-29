#!/usr/bin/env python3
"""turns.py MACHINE CONFIG STEPS [LO HI]: print the tape at every step where the head turns."""
import sys
sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/few')
from sim import parse, conf
m = sys.argv[1]; tm = parse(m); q, tape, pos = conf(sys.argv[2]); steps = int(sys.argv[3])
lo = int(sys.argv[4]) if len(sys.argv) > 4 else min(tape) - 2
hi = int(sys.argv[5]) if len(sys.argv) > 5 else max(tape) + 6
last = None
def show(t):
    return f'{t:5d} ' + ''.join((chr(65 + q) if p == pos else ' ') + str(tape.get(p, 0)) for p in range(lo, hi))
print(show(0))
for t in range(steps):
    a = tm[q, tape.get(pos, 0)]
    if a is None:
        print(show(t), 'halt'); break
    w, d, q2 = a
    if last is not None and d != last:
        print(show(t))
    last = d
    tape[pos] = w; pos += d; q = q2
