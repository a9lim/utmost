"""Backward reachability from the halt for IPQ44's system.

A push is injective: T(q) ++ [0, 1] ends in 0 0 1 (or is [0, 1]) and
T(q) ++ [1] ends in 1 1, so q' has at most one preimage, found by
differencing (a local map).  A delete's preimages add one front cell.
The set of configurations (phase, queue) from which a program halts is the
backward closure of {(phase, []) : command at phase is a delete}.  If the
closure is finite, halting for that program is decided by membership.

    backward.py PROGRAM [MAXSTATES]
"""
import sys
from collections import deque


def diff(w):
    out, prev = [], 0
    for b in w:
        out.append(b ^ prev)
        prev = b
    return out


def inv_push(q):
    if list(q) == [0, 1]:
        return ()
    if len(q) >= 3 and q[-3:] == (0, 0, 1):
        return tuple(diff(q[:-2]))
    if len(q) >= 2 and q[-2:] == (1, 1):
        return tuple(diff(q[:-1]))
    return None


def closure(prog, maxstates=200000):
    N = len(prog)
    start = [(f, ()) for f in range(N) if prog[f] == 1]
    seen = set(start)
    dq = deque(start)
    maxlen = 0
    while dq:
        f, q = dq.popleft()
        g = (f - 1) % N
        if prog[g] == 1:
            preds = [(0,) + q, (1,) + q]
        else:
            p = inv_push(q)
            preds = [] if p is None else [p]
        for p in preds:
            s = (g, p)
            if s not in seen:
                seen.add(s)
                maxlen = max(maxlen, len(p))
                if len(seen) > maxstates:
                    return None, len(seen), maxlen
                dq.append(s)
    return seen, len(seen), maxlen


if __name__ == '__main__':
    prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
    ms = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    seen, size, ml = closure(prog, ms)
    print(sys.argv[1], 'finite' if seen is not None else 'EXPLODES (>%d)' % ms, 'states', size, 'max len', ml)
