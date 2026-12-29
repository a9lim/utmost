#!/usr/bin/env python3
"""Candidate frontier potentials for T10 evaluated directly on configurations, step by step on
real runs: where each rises, and whether it falls at the exempt steps (D0/B0 on the blank with
0 0 behind, outside the closed set).

    phistep.py N SEED VARIANT
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'counters6'))
import fpot
import frontev as FE

RN = fpot.RN


def wall_of(tape, pos):
    for i in range(pos, 0, -1):
        if tape[i] == 1 and tape[i - 1] == 1:
            return i
    return None


def zones(tape, pos):
    """Static wall parse: list of (cell, H, d, sentinel) for zones, plus the parse start."""
    w = wall_of(tape, pos)
    if w is None:
        ones = [i for i, x in enumerate(tape) if x]
        if not ones:
            return [], None
        start = ones[0]; ph = 'BL'
    else:
        start = w + 1; ph = 'W'
    cells = tape[start:]
    n = len(cells)
    while n and cells[n - 1] == 0:
        n -= 1
    cells = cells[:n]
    get = lambda i: cells[i] if 0 <= i < n else 0
    phs = fpot.fparse(cells, ph)
    last = n - 1
    starts = [i for i, p in enumerate(phs) if (p in ('U', 'E') or (p == 'W' and cells[i] == 0)) and i <= last]
    out = []
    for i, p in enumerate(phs):
        if p in ('U', 'BL') and cells[i] == 1 and get(i + 1) == 0:
            above = sum(1 for s in starts if s > i)
            d = get(i + 2); e = get(i + 3)
            sent = above == 0 and d == 1 and e == 0
            out.append((start + i, above, d, sent))
    return out, start


def phi(q, tape, pos, variant):
    zs, st = zones(tape, pos)
    F = sum(H + d for (c, H, d, s) in zs if not s)
    if variant == 'F':
        return F
    pend = 0
    if q == 0:
        pend = sum(1 for (c, H, d, s) in zs if not s and c < pos)
    if variant == 'P':
        return F - pend
    raise SystemExit('variant?')


def isE(q, tape, pos, hi):
    return q in (1, 3) and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0


def main():
    n = int(sys.argv[1]); rng = random.Random(int(sys.argv[2])); var = sys.argv[3]
    rises = {}; steps = 0; Eweak = {}; Estrict = 0
    for k in range(n):
        cells = fpot.gen(rng); off = 300
        L = len(cells) + 2 * off; tape = [0] * L
        for i, c in enumerate(cells): tape[off + i] = c
        pos = off; q = 1
        hi = max(i for i in range(L) if tape[i])
        f = phi(q, tape, pos, var)
        for t in range(6000):
            if FE.audit.member(FE.PATS, q, tape, pos): break
            a = FE.T[q, tape[pos]]
            if a is None: break
            w, d, q2 = a
            key0 = ('ABCD'[q], tape[pos], ''.join(map(str, tape[pos - 3:pos])), ''.join(map(str, tape[pos + 1:pos + 4])))
            e = isE(q, tape, pos, hi)
            tape[pos] = w; pos += d; q = q2
            if w == 1 and pos - d > hi: hi = pos - d
            if FE.audit.member(FE.PATS, q, tape, pos): break
            f2 = phi(q, tape, pos, var); steps += 1
            if f2 > f:
                rises[key0] = rises.get(key0, 0) + 1
            if e:
                if f2 < f: Estrict += 1
                else: Eweak[key0] = Eweak.get(key0, 0) + 1
            f = f2
    print('steps', steps, 'rises', sum(rises.values()), 'E strict', Estrict, 'E not strict', sum(Eweak.values()))
    for k, v in sorted(rises.items(), key=lambda kv: -kv[1])[:20]:
        print('  rise %-3s %s  left %s right %s : %d' % (k[0], k[1], k[2], k[3], v))
    for k, v in sorted(Eweak.items(), key=lambda kv: -kv[1])[:6]:
        print('  Eweak %-3s %s  left %s right %s : %d' % (k[0], k[1], k[2], k[3], v))


if __name__ == '__main__':
    main()
