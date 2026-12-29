#!/usr/bin/env python3
"""F (`fpot.py`) step by step on real runs: where it rises, by transition and local cells.

    fstep.py N SEED
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import fpot
from macro import audit, T, PATS


def Fat(tape, pos):
    w = None
    for i in range(pos - 1, 0, -1):
        if tape[i] == 1 and tape[i - 1] == 1:
            w = i; break
    if w is None:
        ones = [i for i, x in enumerate(tape) if x]
        if not ones: return 0
        lo = ones[0]; ph = 'BL'; start = lo
        cells = tape[start:]
    else:
        cells = tape[w + 1:]; ph = 'W'
    while cells and cells[-1] == 0: cells = cells[:-1]
    return fpot.F(cells, ph)


def main():
    rng = random.Random(int(sys.argv[2])); n = int(sys.argv[1])
    rises = {}; steps = 0
    for k in range(n):
        cells = fpot.gen(rng); off = 300
        L = len(cells) + 2 * off; tape = [0] * L
        for i, c in enumerate(cells): tape[off + i] = c
        pos = off; q = 1
        f = Fat(tape, pos)
        for t in range(6000):
            if audit.member(PATS, q, tape, pos): break
            a = T[q, tape[pos]]
            if a is None: break
            w, d, q2 = a
            key0 = ('ABCD'[q], tape[pos], ''.join(map(str, tape[pos - 3:pos])), ''.join(map(str, tape[pos + 1:pos + 4])))
            tape[pos] = w; pos += d; q = q2
            f2 = Fat(tape, pos); steps += 1
            if f2 > f:
                rises[key0] = rises.get(key0, 0) + 1
            f = f2
    print('steps', steps, 'rises', sum(rises.values()))
    for k, v in sorted(rises.items(), key=lambda kv: -kv[1])[:25]:
        print('  %-3s %s  left %s right %s : %d' % (k[0], k[1], k[2], k[3], v))


if __name__ == '__main__':
    main()
