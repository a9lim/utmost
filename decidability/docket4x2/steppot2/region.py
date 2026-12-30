#!/usr/bin/env python3
"""region.py: is the region right of the start cell a finite set of words?

    region.py MACHINE SIDE [-N STEPS] [-W MAXWORDS] [-K MAXLEN] [-v]

SIDE R: the frontier is on the right (as for ret.py, SIDE L reflects the table first). The
region is the cells right of the start cell `P`, blank at the start. It changes only in
*excursions*: the head steps from `P` into `P + 1` by a right move, so in a state that some
right move enters (`Qin`), and runs until it steps back onto `P`. Everything left of `P + 1`
is a wall the excursion never reads. Starting from the blank word, every (state of `Qin`,
word) is run to its exit (head back at cell 0), a halt, or STEPS steps; the words it leaves
are added, until no new word appears (a *region certificate*: every excursion from a word of
the set halts or comes back with a word of the set, never past cell K) or the set passes
MAXWORDS words or MAXLEN cells.

Printed: the words, the entry states, the longest excursion, the furthest cell, and whether
the closure is finite. Excursions that run STEPS steps or past MAXLEN without exit are listed
(with what they do: a run off to the right over blanks is a translated cycler).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ret  # noqa: E402


def parse(m):
    T = {}
    for q, row in enumerate(m.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if (c[0] == '-' or c[2] == 'Z') else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T


def trim(cells):
    while cells and cells[-1] == 0:
        cells.pop()
    return tuple(cells)


def in_closed(closed, q, tape, pos):
    """The configuration is in a free-left pattern of the closed set, whatever lies at cells
    <= 0: the pattern's fixed left part lies inside cells 1 .. pos - 1."""
    hi = max([k for k, v in tape.items() if v] + [pos])
    R = ''.join(str(tape.get(i, 0)) for i in range(pos + 1, hi + 1)).rstrip('0')
    for c in closed:
        if q not in c.states or not c.left.startswith('.*'):
            continue
        if c.heads is not None and tape.get(pos, 0) not in c.heads:
            continue
        fixed = c.left[2:]
        if len(fixed) > pos - 1:
            continue
        Lw = ''.join(str(tape.get(i, 0)) for i in range(pos - len(fixed), pos))
        if not re.fullmatch(fixed.replace('.', '[01]'), Lw):
            continue
        if c._half(c.rre, R, False):
            return True
    return False


def excursion(T, q, w, N, K, closed=()):
    """Run from state q at cell 1 over region w (cells 1..). Returns (kind, q', w', steps, maxpos)."""
    tape = {i + 1: c for i, c in enumerate(w)}
    pos, mx = 1, 1
    for t in range(N):
        if closed and in_closed(closed, q, tape, pos):
            return 'closed', q, None, t, mx
        tr = T[q, tape.get(pos, 0)]
        if tr is None:
            return 'halt', q, None, t + 1, mx
        wr, d, q = tr
        tape[pos] = wr
        pos += d
        mx = max(mx, pos)
        if pos == 0:
            hi = max(list(tape) + [0])
            return 'exit', q, trim([tape.get(i, 0) for i in range(1, hi + 1)]), t + 1, mx
        if pos > K:
            return 'far', q, None, t + 1, mx
    return 'long', q, None, N, mx


def closure(m, N=2000, maxw=200, K=60, use_closed=True):
    T = parse(m)
    closed = ret.closed_for(m) if use_closed else ()
    nq = len(m.split('_'))
    qin = sorted({a[2] for a in T.values() if a is not None and a[1] > 0})
    words = {(): None}
    todo = [()]
    bad = []
    longest = 0
    far = 0
    edges = {}
    while todo:
        w = todo.pop()
        for q in qin:
            kind, q2, w2, t, mx = excursion(T, q, w, N, K, closed)
            longest = max(longest, t)
            far = max(far, mx)
            edges[q, w] = (kind, q2, w2, t, mx)
            if kind == 'exit':
                if w2 not in words:
                    words[w2] = (q, w)
                    todo.append(w2)
                    if len(words) > maxw:
                        return qin, words, bad + [('toomany', q, w)], longest, far, edges, nq
            elif kind not in ('halt', 'closed'):
                bad.append((kind, q, w, t, mx))
    return qin, words, bad, longest, far, edges, nq


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    side = a.pop(0)
    N, maxw, K, v = 2000, 200, 60, False
    while a:
        x = a.pop(0)
        if x == '-N':
            N = int(a.pop(0))
        elif x == '-W':
            maxw = int(a.pop(0))
        elif x == '-K':
            K = int(a.pop(0))
        elif x == '-v':
            v = True
    if side == 'L':
        m = ret.reflect_machine(m)
    qin, words, bad, longest, far, edges, nq = closure(m, N, maxw, K)
    s = lambda w: ''.join(map(str, w)) or '-'
    print('%s (frontier right) Qin=%s words=%d longest=%d furthest=%d %s' % (
        m, ''.join('ABCD'[q] for q in qin), len(words), longest, far,
        'FINITE' if not bad else 'OPEN %d bad' % len(bad)))
    if v or len(words) <= 24:
        print('  words:', ' '.join(s(w) for w in sorted(words, key=lambda w: (len(w), w))))
    for b in bad[:8]:
        print('  bad:', b[0], 'ABCD'[b[1]], s(b[2]), *b[3:])


if __name__ == '__main__':
    main()
