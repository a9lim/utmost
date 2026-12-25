#!/usr/bin/env python3
"""Traces for the (4, 2) docket.

    tm.py SPEC table                     the transition table
    tm.py SPEC run CONFIG [STEPS]        every step from CONFIG (default 60)
    tm.py SPEC turns CONFIG [STEPS]      only the steps where the head turns
    tm.py SPEC ends CONFIG [STEPS]       only the steps where the head is on a
                                         blank beyond the support (a visit to
                                         an end), with the step number
    tm.py SPEC open SPAN [STEPS]         start configurations of that span that
                                         do not halt within STEPS (default 20000)

A machine is rows A, B, ... joined by '_', each cell 'wDq' or '---'. A
configuration is 'B:01[1]0': state, tape, head in brackets, blanks beyond.
Halting takes one step and leaves the tape alone.
"""
import sys
from itertools import product


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def table(spec):
    T = parse(spec)
    rows = {}
    for (q, s), a in sorted(T.items()):
        rows.setdefault(q, []).append(
            '%d -> halt' % s if a is None else '%d -> %d%c%c' % (s, a[0], 'L' if a[1] < 0 else 'R', 65 + a[2]))
    return '\n'.join('%c: %s' % (65 + q, '   '.join(r)) for q, r in rows.items())


def parse_cfg(text):
    st, rest = text.split(':')
    cells, head = [], None
    for ch in rest:
        if ch == '[':
            head = len(cells)
        elif ch != ']':
            cells.append(int(ch))
    return ord(st) - 65, {j - head: c for j, c in enumerate(cells) if c}, 0


def fmt(q, tape, pos, lo=None, hi=None):
    nz = [k for k, v in tape.items() if v]
    a, b = min(nz + [pos]), max(nz + [pos])
    lo = a if lo is None else min(lo, a)
    hi = b if hi is None else max(hi, b)
    out = [chr(65 + q), ':']
    for i in range(lo, hi + 1):
        c = str(tape.get(i, 0))
        out.append('[' + c + ']' if i == pos else ' ' + c + ' ' if False else c)
    return ''.join(out)


def steps(T, cfg, cap):
    """Yield (t, q, tape, pos, direction of the step taken to get here)."""
    q, tape, pos = cfg
    tape = dict(tape)
    d = 0
    for t in range(cap + 1):
        yield t, q, tape, pos, d
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            yield t + 1, None, tape, pos, 0
            return
        if a[0]:
            tape[pos] = a[0]
        else:
            tape.pop(pos, None)
        pos += a[1]
        d = a[1]
        q = a[2]


def halts(T, cfg, cap):
    q, tape, pos = cfg
    tape = dict(tape)
    for t in range(cap):
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            return t + 1
        if a[0]:
            tape[pos] = a[0]
        else:
            tape.pop(pos, None)
        pos += a[1]
        q = a[2]
    return None


def starts(m, span):
    """Every start whose cells fit a window of `span` with the head in it and
    whose window is exactly the support plus the head."""
    for cells in product((0, 1), repeat=span):
        for head in range(span):
            if span > 1 and cells[0] == 0 and head != 0:
                continue
            if span > 1 and cells[-1] == 0 and head != span - 1:
                continue
            for q in range(m):
                yield q, {j - head: c for j, c in enumerate(cells) if c}, 0


def main():
    spec, what = sys.argv[1], sys.argv[2]
    T = parse(spec)
    m = len(spec.split('_'))
    if what == 'table':
        print(table(spec))
        return
    if what == 'open':
        span = int(sys.argv[3])
        cap = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
        n = k = 0
        for cfg in starts(m, span):
            n += 1
            if halts(T, cfg, cap) is None:
                k += 1
                if k <= 40:
                    print(fmt(*cfg))
        print('%d of %d starts of span %d do not halt within %d steps' % (k, n, span, cap))
        return
    cfg = parse_cfg(sys.argv[3])
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    prev = 0
    last = None
    for t, q, tape, pos, d in steps(T, cfg, cap):
        if q is None:
            print('%6d  halt' % t)
            break
        nz = [k for k, v in tape.items() if v]
        if what == 'run':
            show = True
        elif what == 'turns':
            show = last is not None and d != 0 and prev != 0 and d != prev
        else:
            show = not nz or pos < min(nz) or pos > max(nz)
        if what == 'turns' and show:
            print('%6d  %s' % last)
        elif show:
            print('%6d  %s' % (t, fmt(q, tape, pos)))
        last = (t, fmt(q, tape, pos))
        if d:
            prev = d


if __name__ == '__main__':
    main()
