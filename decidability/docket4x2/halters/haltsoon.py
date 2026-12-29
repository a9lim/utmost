#!/usr/bin/env python3
"""haltsoon.py SPEC [MAXW] [MAXSTEPS]: frontier patterns every configuration of which halts within
MAXSTEPS steps, read off by running the machine on the cells the pattern fixes and stopping if it
would read a cell the pattern leaves free.

Patterns: Q:[s]w.* (left half blank, head on s, right half starting with w) and Q:.*w[s] (right
half blank, left half ending with w next to the head), w of length 0 to MAXW. Printed are the
maximal ones: a pattern whose shorter version (w with its last cell dropped) already halts is
left out."""
import sys
from itertools import product
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse

spec = sys.argv[1]
maxw = int(sys.argv[2]) if len(sys.argv) > 2 else 3
maxs = int(sys.argv[3]) if len(sys.argv) > 3 else 40
T = parse(spec)


def halts_known(q, known, free_from, side, pos=0):
    """known: dict pos -> sym (cells fixed), free cells are those on the free side beyond the
    prefix: side 'L' means left blank (cells < 0 blank), right cells > len(w) free."""
    tape = dict(known)
    for t in range(maxs):
        if pos not in tape:
            if (side == 'L' and pos < 0) or (side == 'R' and pos > 0):
                tape[pos] = 0
            else:
                return None  # reads a free cell
        a = T[(q, tape[pos])]
        if a is None:
            return t + 1
        tape[pos] = a[0]
        pos += a[1]
        q = a[2]
    return None


out = []
for side in 'LR':
    for q in range(4):
        for s in (0, 1):
            for L in range(maxw + 1):
                for w in product((0, 1), repeat=L):
                    known = {0: s}
                    for i, x in enumerate(w):
                        known[(i + 1) if side == 'L' else -(i + 1)] = x
                    h = halts_known(q, known, None, side)
                    if h is None:
                        continue
                    # skip if a shorter prefix already halts
                    shorter = False
                    for L2 in range(L):
                        k2 = {0: s}
                        for i, x in enumerate(w[:L2]):
                            k2[(i + 1) if side == 'L' else -(i + 1)] = x
                        if halts_known(q, k2, None, side) is not None:
                            shorter = True
                            break
                    if shorter:
                        continue
                    ws = ''.join(map(str, w))
                    pat = ('%s:[%d]%s.*' % ('ABCD'[q], s, ws)) if side == 'L' else ('%s:.*%s[%d]' % ('ABCD'[q], ws[::-1], s))
                    out.append((pat, h))
for p, h in out:
    print('%s\t%d' % (p, h))
