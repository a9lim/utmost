"""T10's hand counter potential on real configurations: where does it rise?

    t10phi.py CONFIG STEPS      a trace, printing each step where Psi = 2 rem + [A] does not fall
    t10phi.py --random N SEED   random starts of span 8 to 40, counting rises by (state, symbol)
"""
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit  # noqa: E402
import t10  # noqa: E402

T = audit.parse(t10.SPEC)
PATS = audit.load(t10.CLOSED)
ZS = {t10.Z1S, t10.Z1FC, t10.Z0C, t10.Z1FD, t10.Z0D}
ES = {t10.E0C, t10.E0D, t10.E1D}


def left_vals(cells):
    a, pt, L = 0, 0, 0
    for x in cells:
        a2 = t10.DL[a * 2 + x]
        if a2 == t10.Z1S:
            pt2 = 0
        elif a in t10.DG:
            pt2 = 2 * pt + 1
        else:
            pt2 = pt
        if a2 in t10.CLEAN:
            L2 = 0
        else:
            L2 = pt if a in t10.CLEAN else L
            if a in t10.DG and x == 0:
                L2 += pt + 1
        a, pt, L = a2, pt2, L2
    return a, pt, L


def right_vals(cells):
    """cells in tape order from the head outward; read from the far end."""
    sn, VZ, VD, VE = 0, 0, 0, 0
    for x in reversed(cells):
        sn, VZ, VD, VE = (1 if x else sn), (VZ if x else VD), (2 * VE if x else 2 * VE + sn), (0 if x else VZ)
    return sn, VZ, VD, VE


def step_vals(vals, x):
    sn, VZ, VD, VE = vals
    return (1 if x else sn), (VZ if x else VD), (2 * VE if x else 2 * VE + sn), (0 if x else VZ)


def psi(q, tape, pos):
    lo, hi = 0, len(tape)
    while lo < pos and tape[lo] == 0:
        lo += 1
    while hi > pos + 1 and tape[hi - 1] == 0:
        hi -= 1
    a, pt, L = left_vals(tape[lo:pos])
    rv = step_vals(right_vals(list(tape[pos + 1:hi])), tape[pos])
    if q == 0:
        sigma = 'Z' if a in ZS or a == t10.BL else ('D' if a in t10.DG else 'E')
    else:
        sigma = 'ZDE'[q - 1]
    V = {'Z': rv[1], 'D': rv[2], 'E': rv[3]}[sigma]
    P = pt + 1
    if q == 0 and tape[pos] == 1 and pos > 0 and tape[pos - 1] == 1:
        rem = rv[1]          # a solid turn: the sweep starts afresh at this run
    elif q == 0:
        rem = (pt if a in t10.CLEAN else L) + P * V
    else:
        rem = P * V
    return 2 * rem + (1 if q == 0 else 0), (a, sigma)


def trace(q, cells, pos, steps, quiet=False, pad=4096):
    tape = bytearray(pad) + bytearray(cells) + bytearray(pad)
    pos += pad
    prev = None
    rises = []
    for t in range(steps):
        if not os.environ.get('NOSTOP') and audit.member(PATS, q, tape, pos):
            return 'enter', t, rises
        a = T[q, tape[pos]]
        if a is None:
            return 'halt', t, rises
        v, info = psi(q, tape, pos)
        if prev is not None and v > prev[0]:
            rises.append((prev[1] + ' -> ' + audit.show(q, tape, pos), prev[2], v - prev[0]))
            if not quiet:
                print('rise %d at t=%d: %s -> %s' % (v - prev[0], t, prev[1], audit.show(q, tape, pos)))
        prev = (v, audit.show(q, tape, pos), (q, tape[pos]))
        w, d, q2 = a
        tape[pos] = w
        pos += d
        q = q2
    return 'open', steps, rises


if __name__ == '__main__':
    if sys.argv[1] == '--random':
        N, seed = int(sys.argv[2]), int(sys.argv[3])
        rng = random.Random(seed)
        fates = Counter()
        where = Counter()
        ex = {}
        for _ in range(N):
            span = rng.randint(8, 40)
            cells = [rng.randint(0, 1) for _ in range(span)]
            q = rng.randrange(4)
            pos = rng.randrange(span)
            fate, t, rises = trace(q, cells, pos, 20000, quiet=True)
            fates[fate] += 1
            for desc, key, amt in rises:
                where[key] += 1
                if key not in ex or len(desc) < len(ex[key][0]):
                    ex[key] = (desc, amt)
        print(fates)
        for k, v in where.most_common():
            print(v, 'ABCD'[k[0]], k[1], ex[k])
    else:
        text = audit.show  # noqa
        st, rest = sys.argv[1].split(':')
        cells = [int(c) for c in rest.replace('[', '').replace(']', '')]
        pos = rest.index('[')
        print(trace(ord(st) - 65, cells, pos, int(sys.argv[2]))[:2])
