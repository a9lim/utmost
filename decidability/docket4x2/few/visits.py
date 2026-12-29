#!/usr/bin/env python3
"""visits.py MACHINE STATE SIDE [N] [LEN] [STEPS]: visit chains of a frontier exemption.

The exempt configurations are STATE on a blank at the SIDE ('L' or 'R') end of the tape, with a
free word on the other side. Each run is cut at its returns to (STATE, a blank at the same end),
and the free word at each return is printed, nearest the head first, with run lengths. Few lane,
4x2-few.md."""
import random
import sys


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


def word(tape, pos, side):
    """the free side's cells, nearest the head first, trailing blanks trimmed"""
    if side == 'R':   # head at the right end, word to the left
        ks = [k for k in tape if k < pos and tape[k]]
        if not ks:
            return ''
        return ''.join(str(tape.get(k, 0)) for k in range(pos - 1, min(ks) - 1, -1))
    ks = [k for k in tape if k > pos and tape[k]]
    if not ks:
        return ''
    return ''.join(str(tape.get(k, 0)) for k in range(pos + 1, max(ks) + 1))


def at_end(tape, pos, side):
    if tape.get(pos, 0):
        return False
    if side == 'R':
        return not any(v for k, v in tape.items() if k > pos)
    return not any(v for k, v in tape.items() if k < pos)


def chain(tm, st, side, w, steps):
    tape = {}
    for i, c in enumerate(w):
        tape[(-1 - i) if side == 'R' else (1 + i)] = int(c)
    q, pos = st, 0
    out = [w]
    for t in range(steps):
        a = tm[q, tape.get(pos, 0)]
        if a is None:
            return out, 'halt', t + 1
        wr, d, q = a
        tape[pos] = wr
        pos += d
        if q == st and at_end(tape, pos, side):
            out.append(word(tape, pos, side))
    return out, 'run', steps


def rl(w):
    if not w:
        return '()'
    s, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        s.append(f'{w[i]}^{j-i}' if j - i > 1 else w[i])
        i = j
    return ' '.join(s)


if __name__ == '__main__':
    m, st, side = sys.argv[1], ord(sys.argv[2]) - 65, sys.argv[3]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    ln = int(sys.argv[5]) if len(sys.argv) > 5 else 16
    steps = int(sys.argv[6]) if len(sys.argv) > 6 else 5000
    tm = parse(m)
    random.seed(1)
    for _ in range(n):
        w = ''.join(random.choice('01') for _ in range(ln))
        out, r, t = chain(tm, st, side, w, steps)
        print(r, t, ' -> '.join(rl(x) for x in out))
