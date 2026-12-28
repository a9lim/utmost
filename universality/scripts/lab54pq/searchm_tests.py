#!/usr/bin/env python3
"""Tests for searchm.c: layout M, one command at a time, parity queue.

Queues of the words 1 and 0 1 (front first), command sequences of up to
four commands, ordered short first. Symbols: bit 0 -> 1, bit 1 -> 2.
"""
import itertools
import random
import sys


def ref(cmd, q):
    if cmd:
        return None if not q else q[1:]
    return q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])


def queues(maxbits):
    out = [[]]
    frontier = [[]]
    while frontier:
        nxt = []
        for q in frontier:
            for w in ([1], [0, 1]):
                r = q + w
                if len(r) <= maxbits:
                    out.append(r)
                    nxt.append(r)
        frontier = nxt
    return out


def line(q, cmds):
    parts = [str(len(q))] + [str(b + 1) for b in q]
    ops = []
    cur = list(q)
    for c in cmds:
        nxt = ref(c, cur)
        if nxt is None:
            ops.append(f'{c} 1')
            break
        ops.append(f'{c} 0 E {len(nxt)} ' + ' '.join(str(b + 1) for b in nxt))
        cur = nxt
    return 'T ' + ' '.join(parts) + f' {len(ops)} ' + ' '.join(ops)


def main():
    maxbits = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    maxops = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    tests = []
    for n in range(1, maxops + 1):
        for q in queues(maxbits):
            for cmds in itertools.product((0, 1), repeat=n):
                tests.append((len(q) + 3 * n, q, cmds))
    rng = random.Random(54)
    for _ in range(300):
        q = []
        for _ in range(rng.randint(0, 5)):
            q += [1] if rng.random() < 0.5 else [0, 1]
        cmds = [rng.randint(0, 1) for _ in range(rng.randint(4, 7))]
        tests.append((100 + len(q) + 3 * len(cmds), q, tuple(cmds)))
    tests.sort(key=lambda t: t[0])
    for _, q, cmds in tests:
        print(line(q, cmds))


if __name__ == '__main__':
    main()
