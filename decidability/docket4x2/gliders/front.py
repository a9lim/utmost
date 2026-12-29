#!/usr/bin/env python3
"""front.py SPEC CONFIG STEPS W [SKIP]: run from CONFIG (tr.py syntax) and, each time
the head reaches a new leftmost cell, print step, steps since the last record,
state and the W cells from the head rightward (head cell bracketed).
Records before cell -SKIP (relative to the start's leftmost cell) are not printed.
"""
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from tr import parse, parse_cfg

tm = parse(sys.argv[1])
q, tape, head = parse_cfg(sys.argv[2])
steps = int(sys.argv[3]); W = int(sys.argv[4]); skip = int(sys.argv[5]) if len(sys.argv) > 5 else 0
lo = min(tape)
last = 0
for t in range(steps):
    tr = tm[q, tape.get(head, 0)]
    if tr is None:
        print(t, 'HALT'); break
    w, d, q = tr
    tape[head] = w
    head += d
    if head < lo:
        lo = head
        if -lo >= skip:
            s = ''.join(('[%d]' % tape.get(p, 0)) if p == head else str(tape.get(p, 0)) for p in range(head, head + W))
            print('%8d %5d %5d %s %s' % (t + 1, t + 1 - last, head, chr(65 + q), s))
        last = t + 1
