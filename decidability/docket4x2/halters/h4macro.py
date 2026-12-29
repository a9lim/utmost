#!/usr/bin/env python3
"""H4 = 0LB---_1LC1LB_1RD0RD_1LA1RC. Check the macro:
B at b: r = first 0 at or left of b; x_r := 1; toggle r-1, r+1, ..., p-1 where p = first
D-cell r+2k (k>=1) holding 0; x_p := 1; halt if new x_{p-1} == 1 else B at p-2."""
import random, sys
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse

T = parse('0LB---_1LC1LB_1RD0RD_1LA1RC')


def real(tape, b, cap=10**6):
    """run from B at b; return list of (b) at each B-entry after a left move from A, and steps."""
    q, pos, tape = 1, b, dict(tape)
    rounds = [b]
    for t in range(cap):
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if a is None:
            return rounds, tape, t + 1
        if a[0]:
            tape[pos] = 1
        else:
            tape.pop(pos, None)
        if q == 0 and a[2] == 1:  # A -> B
            rounds.append(pos + a[1])
        pos += a[1]
        q = a[2]
    return None


def macro(tape, b):
    x = dict(tape)
    rounds = [b]
    while True:
        r = b
        while x.get(r, 0) == 1:
            r -= 1
        x[r] = 1
        k = 1
        while x.get(r + 2 * k, 0) == 1:
            k += 1
        p = r + 2 * k
        for j in range(r - 1, p, 2):
            x[j] = 1 - x.get(j, 0)
        x[p] = 1
        if x[p - 1] == 1:
            return rounds, {i: v for i, v in x.items() if v}
        b = p - 2
        rounds.append(b)


for trial in range(3000):
    L = random.randint(1, 14)
    tape = {i: random.randint(0, 1) for i in range(L)}
    tape = {i: v for i, v in tape.items() if v}
    b = random.randint(0, L - 1)
    r1 = real(tape, b)
    r2 = macro(tape, b)
    assert r1[0] == r2[0] and {i: v for i, v in r1[1].items() if v} == r2[1], (tape, b)
print('ok')
