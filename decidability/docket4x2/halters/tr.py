#!/usr/bin/env python3
"""tr.py SPEC CONFIG [STEPS] [mode]: aligned trace. mode: all | turns | left | right
Prints the tape on a fixed absolute window, head as the state letter (upper on 0... shows symbol)."""
import sys
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse, parse_cfg

spec, cfgs = sys.argv[1], sys.argv[2]
cap = int(sys.argv[3]) if len(sys.argv) > 3 else 200
mode = sys.argv[4] if len(sys.argv) > 4 else 'turns'
T = parse(spec)
q, tape, pos = parse_cfg(cfgs)
tape = dict(tape)
hist = []
d = 0
for t in range(cap):
    s = tape.get(pos, 0)
    a = T[(q, s)]
    hist.append((t, q, dict(tape), pos, d))
    if a is None:
        hist.append((t + 1, None, dict(tape), pos, 0))
        break
    if a[0]:
        tape[pos] = a[0]
    else:
        tape.pop(pos, None)
    nd = a[1]
    pos += nd
    d = nd
    q = a[2]
lo = min(min([p for h in hist for p in h[2]] + [h[3] for h in hist]), 0)
hi = max(max([p for h in hist for p in h[2]] + [h[3] for h in hist]), 0)


def show(t, q, tp, p):
    out = []
    for i in range(lo, hi + 1):
        c = tp.get(i, 0)
        if i == p:
            out.append(('abcd'[q] if c == 0 else 'ABCD'[q]) if q is not None else '!')
        else:
            out.append('#' if c else '.')
    return '%6d %s' % (t, ''.join(out))

prevd = 0
for i, (t, q, tp, p, dd) in enumerate(hist):
    nxt = hist[i + 1][4] if i + 1 < len(hist) else 0
    if mode == 'all' or q is None or i == 0:
        print(show(t, q, tp, p))
    elif mode == 'turns' and nxt != dd and nxt != 0:
        print(show(t, q, tp, p))
