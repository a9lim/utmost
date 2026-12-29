#!/usr/bin/env python3
"""blocks.py SPEC CONFIG CAP STATE: print the tape as run lengths of 1s (blocks split by 0s,
'|' for 00) each time the machine is in STATE moving the way it first does at a new extent."""
import sys
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse, parse_cfg
spec, cfg, cap = sys.argv[1], sys.argv[2], int(sys.argv[3])
mode = sys.argv[4] if len(sys.argv) > 4 else 'right'
T = parse(spec)
q, tape, pos = parse_cfg(cfg); tape = dict(tape)
hi = max(list(tape) + [pos]); lo = min(list(tape) + [pos])
def rl(tape, pos):
    nz = sorted(k for k, v in tape.items() if v)
    if not nz: return ''
    a, b = min(nz[0], pos), max(nz[-1], pos)
    s = ''.join('1' if tape.get(i, 0) else '0' for i in range(a, b + 1))
    return s
for t in range(cap):
    s = tape.get(pos, 0)
    a = T[(q, s)]
    if a is None:
        print('halt', t + 1, rl(tape, pos)); break
    if a[0]: tape[pos] = 1
    else: tape.pop(pos, None)
    pos += a[1]; q = a[2]
    if mode == 'right' and pos > hi:
        hi = pos
        s = rl(tape, pos)
        print('%8d R %s' % (t + 1, ' '.join(str(len(x)) for x in s.split('0'))))
    if mode == 'left' and pos < lo:
        lo = pos
        s = rl(tape, pos)
        print('%8d L %s' % (t + 1, ' '.join(str(len(x)) for x in s.split('0'))))
