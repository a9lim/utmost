#!/usr/bin/env python3
"""mitm.py: read an emitted `utmost rank --lean` file (machineClosed, machineExempt) and
simulate, checking membership in the closed set the way Lean's Mitm does.

    mitm.py LEANFILE MACHINE visits L [STEPS]    every exempt config C:w[0] with |w| = L
    mitm.py LEANFILE MACHINE chain WORD [STEPS]  one chain from the exempt config of WORD (nearest first)
"""
import re
import sys
import itertools


def parse_machine(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if (t[0] == '-' or t[2] == 'Z') else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


class Mitm:
    def __init__(self, src, m=4, n=2):
        mm = re.search(r'ofTables (\d+) (\d+) (\d+) (\d+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]\s*(0x[0-9a-f]+|\d+)', src)
        self.m, self.n, self.kL, self.kR = (int(mm.group(i)) for i in range(1, 5))
        self.dL = [int(x) for x in mm.group(5).split(',')]
        self.dR = [int(x) for x in mm.group(6).split(',')]
        self.bits = int(mm.group(7), 0)
        ex = re.search(r'marksOfBits (\d+) (\d+) (\d+) (0x[0-9a-f]+|\d+)', src)
        self.ebits = int(ex.group(4), 0) if ex else 0

    def cl(self, left):  # left nearest first
        a = 0
        for x in reversed(left):
            a = self.dL[a * self.n + x]
        return a

    def cr(self, right):
        b = 0
        for x in reversed(right):
            b = self.dR[b * self.n + x]
        return b

    def idx(self, a, q, s, b):
        return ((a * self.m + q) * self.n + s) * self.kR + b

    def closed(self, q, left, s, right):
        return (self.bits >> self.idx(self.cl(left), q, s, self.cr(right))) & 1 == 1

    def exempt(self, q, left, s, right):
        return (self.ebits >> self.idx(self.cl(left), q, s, self.cr(right))) & 1 == 1


def strip(l):
    l = list(l)
    while l and l[-1] == 0:
        l.pop()
    return l


def run(tm, M, q, left, s, right, steps=100000, maxv=200, trace=False):
    """Run from (q, left, s, right); returns (outcome, visits list, steps)."""
    left, right = list(left), list(right)
    visits = []
    for t in range(steps):
        if t > 0 and M.closed(q, left, s, right):
            return 'closed', visits, t
        if t > 0 and M.exempt(q, left, s, right):
            visits.append((t, q, tuple(strip(left)), s, tuple(strip(right))))
            if len(visits) > maxv:
                return 'many', visits, t
        a = tm[q, s]
        if a is None:
            return 'halt', visits, t
        w, d, q2 = a
        if d == 1:
            left.insert(0, w)
            s = right.pop(0) if right else 0
        else:
            right.insert(0, w)
            s = left.pop(0) if left else 0
        q = q2
    return 'run', visits, steps


def show(left, s, right, q):
    return '%s:%s[%d]%s' % ('ABCD'[q], ''.join(map(str, reversed(left))), s, ''.join(map(str, right)))


def main():
    src = open(sys.argv[1]).read()
    m = sys.argv[2]
    tm = parse_machine(m)
    M = Mitm(src)
    mode = sys.argv[3]
    if mode == 'visits':
        L = int(sys.argv[4])
        steps = int(sys.argv[5]) if len(sys.argv) > 5 else 100000
        from collections import Counter
        out = Counter()
        worst = []
        for q in range(4):
            for w in itertools.product((0, 1), repeat=L):
                w = list(w)
                for side in 'LR':
                    lw, rw = (w, []) if side == 'L' else ([], w)
                    if not M.exempt(q, lw, 0, rw):
                        continue
                    o, v, t = run(tm, M, q, lw, 0, rw, steps)
                    out[side, o, min(len(v), 6)] += 1
                    worst.append((len(v), t, o, q, (lw, rw)))
        print(sorted(out.items()))
        worst.sort(reverse=True)
        for nv, t, o, q, (lw, rw) in worst[:5]:
            print(nv, t, o, show(lw, 0, rw, q))
    elif mode == 'chain':
        w = [int(c) for c in sys.argv[4]]
        q = 'ABCD'.index(sys.argv[5]) if len(sys.argv) > 5 else 2
        o, v, t = run(tm, M, q, w, 0, [])
        print(o, t)
        for (tt, qq, l, s, r) in v:
            print(tt, show(l, s, r, qq))


if __name__ == '__main__':
    main()
