#!/usr/bin/env python3
"""Late shapes of non-halting runs from random starts (4x2-bouncers.md).

    blate.py SPEC [N] [L] [STEPS] [SEED]

N random starts of L cells (random state, head on a random cell); each run
for STEPS steps. For the runs that have not halted, the configuration at the
last few records (head beyond everything visited before), the tape written
with runs of a repeated block folded as (u)^k. Also how many halted, and the
largest halting time.
"""
import random
import sys

sys.path.insert(0, __import__('os').path.dirname(__file__))
from tm import parse  # noqa: E402


def fold(s):
    """Fold runs of a block of period 1..6 repeated at least 3 times."""
    out, i = [], 0
    while i < len(s):
        best = None
        for p in range(1, 7):
            u = s[i:i + p]
            if len(u) < p:
                break
            k = 1
            while s[i + k * p:i + (k + 1) * p] == u:
                k += 1
            if k >= 3 and (best is None or k * p > best[0] * len(best[1])):
                best = (k, u)
        if best:
            k, u = best
            out.append(' (%s)^%d ' % (u, k))
            i += k * len(u)
        else:
            out.append(s[i])
            i += 1
    return ' '.join(''.join(out).split())


def show(q, tape, pos, lo, hi):
    s = ''.join(str(tape.get(i, 0)) for i in range(lo, pos))
    h = str(tape.get(pos, 0))
    r = ''.join(str(tape.get(i, 0)) for i in range(pos + 1, hi + 1))
    return '%c: %s [%s] %s' % (65 + q, fold(s), h, fold(r))


def main():
    spec = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    L = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
    rnd = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    T = parse(spec)
    halted, hmax = 0, 0
    for _ in range(n):
        q = rnd.randrange(4)
        head = rnd.randrange(L)
        tape = {j - head: 1 for j in range(L) if rnd.random() < 0.5}
        start = show(q, tape, 0, -head, L - 1 - head)
        pos, lo, hi = 0, -head, L - 1 - head
        recs = []
        t = 0
        h = None
        while t < steps:
            a = T[(q, tape.get(pos, 0))]
            if a is None:
                h = t + 1
                break
            if a[0]:
                tape[pos] = 1
            else:
                tape.pop(pos, None)
            pos += a[1]
            q = a[2]
            t += 1
            if pos > hi or pos < lo:
                lo, hi = min(lo, pos), max(hi, pos)
                recs.append((t, show(q, tape, pos, lo, hi)))
                if len(recs) > 6:
                    recs.pop(0)
        if h is not None:
            halted += 1
            hmax = max(hmax, h)
            continue
        print('start', start)
        for t, s in recs:
            print('  %8d  %s' % (t, s))
    print('halted %d of %d, longest %d' % (halted, n, hmax))


if __name__ == '__main__':
    main()
