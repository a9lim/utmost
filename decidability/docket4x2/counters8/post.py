"""Configurations after the last C-crossing outside the closed set, at B-starts, in the unit
parse from the floor (units z.d.e, z = zone run length; '|' marks the unit holding the B-start).
"""
import sys, random
from fresh import T, PATS, audit, tstr

def floor_below(tape, i):
    for k in range(i, 0, -1):
        if tape[k] == 1 and tape[k - 1] == 1: return k   # k = wall's top cell
    return None

def units(tape, wtop, hi, mark=None):
    out = []; i = wtop + 1
    while i <= hi + 3:
        z = 0
        while tape[i] == 1: z += 1; i += 1
        sep, d, e = i, i + 1, i + 2
        s = '%s%d%d' % ('Z' * z if z < 2 else 'W%d' % z, tape[d], tape[e])
        if mark is not None and i - z - 1 <= mark < i + 3 - 0: s = '|' + s
        out.append(s); i += 3
        if i > hi: break
    return ' '.join(out)

def runone(q, cells, pos, N=400000, off=60):
    L = len(cells) + off + 3000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    snaps = []; ncross = 0
    for t in range(N):
        if t % 4 == 0 and audit.member(PATS, q, tape, pos): return 'enter', t, snaps, ncross
        if pos <= 2 or pos >= L - 3: return 'edge', t, snaps, ncross
        a = T[q, tape[pos]]
        if a is None: return 'halt', t, snaps, ncross
        if q == 0 and tape[pos] == 1:
            w = floor_below(tape, pos)
            snaps.append((t, ncross, units(tape, w, hi, pos - 1) if w is not None else 'nofloor'))
        if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                and not audit.member(PATS, q, tape, pos):
            ncross += 1
        w_, d, q2 = a; tape[pos] = w_; pos += d; q = q2
        if w_ == 1 and pos - d > hi: hi = pos - d
    return 'fuel', N, snaps, ncross

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, t, snaps, nc = runone(q, cells, p)
        if nc >= int(sys.argv[4]):
            print('==', res, nc, tstr(cells, p, q, 0, span - 1))
            for s in snaps:
                if s[1] >= nc - 1: print('  t=%-5d c%d  %s' % s)
