"""Exact attractors of Rule 110's left front.

In the frame of the leftmost 1, offset o at time t+1 is
F(x[o-2](t), x[o-1](t), x[o](t)); as a map of x[o] this is id when
x[o-1] = 0, set-1 when (x[o-2], x[o-1]) = (0, 1), not when (1, 1).  Offset -1
is 0 and offset 0 is 1 forever.  So the eventual (periodic) state of the
front is built depth by depth: with the two inputs periodic of period P (a
power of two, a common time origin), depth o is

  * forced, if a set-1 occurs in the period: one periodic sequence, period P;
  * a doubling, if no set-1 and an odd number of nots: period 2P, the two
    starting values give the same sequence shifted by P, and every shallower
    depth is invariant under that shift, so the choice is only the time origin;
  * free, if no set-1 and an even number of nots: period P, two sequences
    (complements), genuinely different states.

This script walks the tree to depth D and reports, per branch, the free and
doubling depths and the final period.  Usage: python attractors.py D [maxbranches]
"""
import sys


def F(a, b, c):
    return (110 >> (a * 4 + b * 2 + c)) & 1


def nextdepth(sa, sb):
    """sa = S[o-2], sb = S[o-1] (tuples, periods powers of 2).
    Returns (kind, [sequences])."""
    P = max(len(sa), len(sb))
    a = [sa[t % len(sa)] for t in range(P)]
    b = [sb[t % len(sb)] for t in range(P)]
    sets = [t for t in range(P) if a[t] == 0 and b[t] == 1]
    if sets:
        t0 = sets[0]
        x = [None] * P
        v = 1
        t = (t0 + 1) % P
        x[t] = v
        for k in range(P - 1):
            v = F(a[t], b[t], v)
            t = (t + 1) % P
            x[t] = v
        assert F(a[t], b[t], v) == x[(t + 1) % P]
        return 'forced', [tuple(x)]
    nots = sum(1 for t in range(P) if a[t] == 1 and b[t] == 1)
    outs = []
    for x0 in (0, 1):
        x = [x0]
        for t in range(2 * P - 1):
            x.append(F(a[t % P], b[t % P], x[-1]))
        if nots % 2 == 0:
            outs.append(tuple(x[:P]))
        else:
            outs.append(tuple(x))
    if nots % 2 == 0:
        return 'free', outs
    return 'double', outs[:1]


def walk(D, maxb=64):
    # branch state: list of sequences S[-1..o], and a log
    branches = [([(0,), (1,)], [])]
    for o in range(1, D + 1):
        nb = []
        for S, log in branches:
            kind, outs = nextdepth(S[-2], S[-1])
            if kind == 'forced':
                nb.append((S + outs, log))
            elif kind == 'double':
                nb.append((S + outs, log + [('d', o)]))
            else:
                for k, x in enumerate(outs):
                    nb.append((S + [x], log + [('f%d' % k, o)]))
        branches = nb
        if len(branches) > maxb:
            print('too many branches at depth', o, len(branches))
            break
    return branches


if __name__ == '__main__':
    D = int(sys.argv[1]); maxb = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    br = walk(D, maxb)
    print(len(br), 'branches to depth', D)
    for S, log in br:
        print('period', max(len(s) for s in S), 'events', log)
