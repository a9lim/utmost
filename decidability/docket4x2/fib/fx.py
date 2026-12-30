#!/usr/bin/env python3
"""fx.py: excursions of #18, #19, #33 past the wall, as a library (heavy8 lane, 4x2-heavy-fib.md).

The three holes have their frontier on the left; they are reflected here, so the region is right
of the wall (cell 0) and an excursion starts on cell 1 in a state a right move enters.

    exc(T, q, w) -> ('exit', q', w') | ('halt', None, None) | ('long', ...)

`w` and `w'` are tuples of cells 1, 2, ... (trailing blanks trimmed).
"""
import itertools

HOLES = {
    18: '---1LB_1RC0LB_0RB0LD_1LA1LD',
    19: '---1LB_1RC0LB_0RB0LD_1LA0LD',
    33: '---1LB_1LA1LC_1RD0LC_0RC0LA',
}


def reflect(m):
    out = []
    for row in m.split('_'):
        cs = [row[i:i + 3] for i in range(0, len(row), 3)]
        cs = [c if c[0] == '-' else c[0] + ('L' if c[1] == 'R' else 'R') + c[2] for c in cs]
        out.append(''.join(cs))
    return '_'.join(out)


def parse(m):
    T = {}
    for q, row in enumerate(m.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T


def machine(h):
    return parse(reflect(HOLES[h]))


def entries(T):
    return sorted({t[2] for t in T.values() if t is not None and t[1] > 0})


def exc(T, q, w, N=10 ** 7, info=False):
    tape = {i + 1: c for i, c in enumerate(w)}
    pos, mx = 1, 1
    for t in range(N):
        tr = T[q, tape.get(pos, 0)]
        if tr is None:
            return ('halt', None, None) + ((t + 1, mx) if info else ())
        wr, d, q = tr
        tape[pos] = wr
        pos += d
        if pos > mx:
            mx = pos
        if pos == 0:
            hi = max(list(tape) + [0])
            cells = [tape.get(i, 0) for i in range(1, hi + 1)]
            while cells and cells[-1] == 0:
                cells.pop()
            return ('exit', q, tuple(cells)) + ((t + 1, mx) if info else ())
    return ('long', q, None) + ((N, mx) if info else ())


def trim(w):
    w = list(w)
    while w and w[-1] == 0:
        w.pop()
    return tuple(w)


def no00(w):
    s = ''.join(map(str, trim(w)))
    return '00' not in s


def words(n, lang=no00):
    for L in range(n + 1):
        for bits in itertools.product((0, 1), repeat=L):
            if bits and bits[-1] == 0:
                continue
            if lang(bits):
                yield bits


def S(w):
    return ''.join(map(str, w)) if w else 'e'


def Q(q):
    return 'ABCD'[q] if q is not None else '-'
