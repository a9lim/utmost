#!/usr/bin/env python3
"""Probes for the counters of (4, 2) (../targets/4x2-counters.md).

A visit (as in extcert.py) is from a left-entered state q on a word u, cell 0 nearest the
head, deeper cells after; it ends when the head steps back off cell 0 to the right. The
side is L (as written) or R (the machine mirrored).

    cntprobe.py SPEC SIDE tree Q WORD [DEPTH]   the visit as its tree of sub-visits
    cntprobe.py SPEC SIDE tails [N]             sampled tails, shortest first
    cntprobe.py SPEC SIDE later [N]             later sub-visits against their parent's word
"""
import sys
from collections import deque
from walkabs import table, mirror, left_forever


def norm(t):
    t = list(t)
    while t and t[-1] == 0:
        t.pop()
    return tuple(t)


def machine(spec, side):
    if side == 'R':
        spec = mirror(spec)
    T, m = table(spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    return T, m, lent


def visit(T, u, q0, steps=200000):
    """('H'|'E'|'?', None, subs) or (r, word left, subs); subs: the sub-visits of cell 0,
    each (state, word below at its start, outcome state, word below at its end)."""
    tape = list(u) + [0] * 4
    pos = 0
    q = q0
    subs = []
    cur = None
    for i in range(steps):
        if pos >= len(tape):
            tape += [0] * 32
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q):
            return 'E', None, subs
        a = T[(q, tape[pos])]
        if a is None:
            return 'H', None, subs
        tape[pos] = a[0]
        npos = pos + (1 if a[1] == 'L' else -1)
        q = a[2]
        if pos == 0 and npos == 1:
            cur = (q, norm(tape[1:]))
        if pos == 1 and npos == 0:
            subs.append(cur + (q, norm(tape[1:])))
            cur = None
        pos = npos
        if pos < 0:
            return q, norm(tape), subs
    return '?', None, subs


def w2s(w):
    return ''.join(map(str, w)) or '.'


def tree(T, q, u, depth, ind=0, out=None):
    r, v, subs = visit(T, u, q)
    L = 'ABCDEFGH'
    print('  ' * ind + '%s:%s -> %s %s  (%d subs)' % (L[q], w2s(u), r if isinstance(r, str) else L[r],
                                                   w2s(v) if v is not None else '', len(subs)))
    if depth > 0:
        for (q2, w, r2, w2) in subs:
            tree(T, q2, w, depth - 1, ind + 1)


def tails(T, lent, N=300, maxlen=40, steps=200000):
    R = {(): None}
    todo = deque([()])
    while todo and len(R) < N:
        u = todo.popleft()
        for q in lent:
            r, v, _ = visit(T, u, q, steps)
            if v is not None and len(v) <= maxlen:
                for k in range(len(v) + 1):
                    t = norm(v[k:])
                    if t not in R:
                        R[t] = None
                        todo.append(t)
    return sorted(R, key=lambda w: (len(w), w))


def toprun(w):
    if not w:
        return (None, 0)
    k = 0
    while k < len(w) and w[k] == w[0]:
        k += 1
    return (w[0], k)


def main():
    spec, side, cmd = sys.argv[1:4]
    T, m, lent = machine(spec, side)
    if cmd == 'tree':
        q = ord(sys.argv[4]) - 65
        u = tuple(int(c) for c in sys.argv[5] if c in '01')
        d = int(sys.argv[6]) if len(sys.argv) > 6 else 1
        tree(T, q, u, d)
    elif cmd == 'tails':
        N = int(sys.argv[4]) if len(sys.argv) > 4 else 60
        for w in tails(T, lent, N):
            print(w2s(w))
    elif cmd == 'later':
        N = int(sys.argv[4]) if len(sys.argv) > 4 else 300
        L = 'ABCDEFGH'
        for u in tails(T, lent, N):
            for q in lent:
                r, v, subs = visit(T, u, q)
                for i, (q2, w, r2, w2) in enumerate(subs):
                    if i == 0:
                        continue
                    if len(w) >= len(u):
                        print('%s:%s  sub %d %s:%s  grow %d  top %s->%s' % (
                            L[q], w2s(u), i, L[q2], w2s(w), len(w) - len(u) + 1, toprun(u[1:]), toprun(w)))


if __name__ == "__main__" and sys.argv[1] != "--survey":
    main()


def survey(spec, side, N=300):
    """per side: later sub-visits (not the first of their cell) on visits from sampled tails;
    how many are on a word no shorter than the parent's, the most growth, and how many of
    those have neither a shorter top run nor a smaller value read from the far end."""
    T, m, lent = machine(spec, side)
    tl = tails(T, lent, N)
    nlater = nlong = maxg = bad_run = bad_val = bad_both = 0
    for u in tl:
        for q in lent:
            r, v, subs = visit(T, u, q, 100000)
            for i, (q2, w, r2, w2) in enumerate(subs):
                if i == 0:
                    continue
                nlater += 1
                if len(w) >= len(u):
                    nlong += 1
                    maxg = max(maxg, len(w) - len(u) + 1)
                    br = not (toprun(w)[1] < toprun(u)[1] and toprun(w)[0] == toprun(u)[0])
                    bv = not (val(w) < val(u))
                    bad_run += br
                    bad_val += bv
                    bad_both += br and bv
    return len(tl), nlater, nlong, maxg, bad_run, bad_val, bad_both


def val(w):
    """the word as a binary number, its far end most significant"""
    return sum(x << i for i, x in enumerate(w))


if __name__ == '__main__' and sys.argv[1] == '--survey':
    for line in open(sys.argv[2]):
        f = line.split('\t')
        print('\t'.join([f[0], f[1]] + [str(x) for x in survey(f[0], f[1])]), flush=True)
