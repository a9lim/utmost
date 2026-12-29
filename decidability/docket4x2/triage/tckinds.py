#!/usr/bin/env python3
"""tckinds.py SPEC N SPAN STEPS [SEED]: the kinds of translated cycler N random starts (span up to
SPAN, head anywhere, any state) run into within STEPS steps, by side, period and shift, with
counts and one start each; also how many halt and how many stay unresolved."""
import os, random, sys
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import evtc
spec, N, span, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
tm = evtc.parse(spec)
kinds = Counter(); ex = {}
for _ in range(N):
    L = rnd.randint(1, span)
    tape = {i: rnd.randint(0, 1) for i in range(L)}
    q, h = rnd.randrange(4), rnd.randrange(L)
    r = evtc.run(tm, q, tape, h, steps)
    if r[0] == 'tc':
        tape2 = dict(tape); hh = h; qq = q
        # shift: replay to t1 and t2 records
        k = ('tc', r[1], r[3] - r[2])
    else:
        k = (r[0],) if r[0] != 'cyc' else ('cyc', r[2] - r[1])
    kinds[k] += 1
    if k not in ex:
        cells = ''.join(str(tape.get(i, 0)) for i in range(L))
        ex[k] = '%s:%s[%s]%s' % ('ABCD'[q], cells[:h], cells[h], cells[h + 1:])
for k, c in kinds.most_common():
    print(c, k, ex[k])
