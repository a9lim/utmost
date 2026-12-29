#!/usr/bin/env python3
"""The frontier potential F of T10 in `f6.py`'s parse, evaluated directly on a tape, and its
check at wall moments (`../../targets/4x2-counters4.md`, counters6 section 5).

F = sum over zones z (a lone 1 read in phase U), the sentinel excepted, of (the unit starts
after z's unit with a 1 at or after them) + (z's digit, two cells on).

    fpot.py N SEED
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import f6
from macro import audit, T, PATS

RN = dict(f6.RNEXT); RN['BL'] = ('BL', 'Z')


def fparse(cells, ph='W'):
    """Phases of cells (nearest the wall first), starting in phase `ph`."""
    out = []
    for x in cells:
        out.append(ph)
        ph = RN[ph][x]
    return out


def F(cells, ph='W'):
    n = len(cells)
    get = lambda i: cells[i] if 0 <= i < n else 0
    phs = fparse(cells, ph)
    last = max([i for i, x in enumerate(cells) if x] + [-1])
    starts = [i for i, p in enumerate(phs) if (p in ('U', 'E') or (p == 'W' and cells[i] == 0)) and i <= last]
    tot = 0
    for i, p in enumerate(phs):
        if p in ('U', 'BL') and cells[i] == 1 and get(i + 1) == 0:
            above = sum(1 for s in starts if s > i)
            d = get(i + 2); e = get(i + 3)
            sent = above == 0 and d == 1 and e == 0
            if not sent:
                tot += above + d
    return tot


def run(q, cells, pos, N, off=700):
    L = len(cells) + 2 * off; tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off; hist = []
    for t in range(N):
        if audit.member(PATS, q, tape, pos): return 'enter', hist
        if pos <= 1 or pos >= L - 2: return 'edge', hist
        a = T[q, tape[pos]]
        if a is None: return 'halt', hist
        if q == 0 and tape[pos] == 1 and tape[pos - 1] == 1:
            ww = pos
            while tape[ww + 1] == 1: ww += 1
            hi = max(i for i in range(L) if tape[i])
            hist.append((t, ww, hi, F(tape[ww + 1:hi + 1]), ''.join(map(str, tape[ww - 1:hi + 1]))))
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
    return 'fuel', hist


def gen(rng):
    if rng.random() < 0.5:
        m = rng.randint(3, 10); t = [1, 1]
        pf = rng.choice([0.1, 0.3]); pd = rng.choice([0.5, 0.9, 1.0]); pe = rng.choice([0, 0.05, 0.1])
        for _ in range(m):
            if rng.random() < pf: t.append(1)
            if rng.random() < 0.05: t.append(1)
            t += [0, 1 if rng.random() < pd else 0, 1 if rng.random() < pe else 0]
        return t
    span = rng.randint(6, 30); p = rng.choice([0.15, 0.3, 0.45])
    return [1, 1] + [1 if rng.random() < p else 0 for _ in range(span)]


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[2])); n = int(sys.argv[1])
    tot = up = grow = gbad = 0
    for k in range(n):
        res, h = run(1, gen(rng), 0, 60000)
        for a, b in zip(h, h[1:]):
            tot += 1
            g = b[2] > a[2]
            grow += g
            if b[3] > a[3] or (g and not b[3] < a[3]):
                if b[3] > a[3]: up += 1
                else: gbad += 1
                if up + gbad <= 6:
                    print('UP' if b[3] > a[3] else 'GROW', a[3], b[3], a[4], '->', b[4])
    print('pairs %d, rises %d, top growths %d, of them not falling %d' % (tot, up, grow, gbad))
