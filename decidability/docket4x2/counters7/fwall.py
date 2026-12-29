#!/usr/bin/env python3
"""F (counters6 section 5) at the wall moments around each exempt step outside the closed set:
does F at the first wall moment after a C-crossing lie below F at the last one before it?
Random starts, so sweeps from above the wall and starts without a wall are included.

    fwall.py N SEED
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import frontev as FE, phistep as PS


def F(tape, pos):
    zs, st = PS.zones(tape, pos)
    return sum(H + d for (c, H, d, s) in zs if not s)


def main():
    n = int(sys.argv[1]); rng = random.Random(int(sys.argv[2]))
    stats = {'ok': 0, 'bad': 0, 'nowall_before': 0, 'end_before_wall': 0}
    for k in range(n):
        span = rng.randint(3, 26); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        off = 800; L = len(cells) + 2 * off; tape = [0] * L
        for i, c in enumerate(cells): tape[off + i] = c
        pos = p + off
        hi = max([i for i in range(L) if tape[i]] + [pos])
        lastF = None; pendingE = None
        for t in range(300000):
            if t % 4 == 0 and FE.audit.member(FE.PATS, q, tape, pos): break
            a = FE.T[q, tape[pos]]
            if a is None: break
            if q == 0 and tape[pos] == 1 and tape[pos - 1] == 1:   # wall moment
                f = F(tape, pos)
                if pendingE is not None:
                    if pendingE[0] is None: stats['nowall_before'] += 1
                    elif f < pendingE[0]: stats['ok'] += 1
                    else:
                        stats['bad'] += 1
                        print('BAD F %s -> %d' % (pendingE[0], f), FE.tstr(cells, p, q if False else 0, 0, span - 1), pendingE[1], FE.tstr(tape, pos, q, off - 2, hi + 2))
                    pendingE = None
                lastF = (f, FE.tstr(tape, pos, q, off - 2, hi + 2))
            if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                    and not FE.audit.member(FE.PATS, q, tape, pos) and pendingE is None:
                pendingE = (lastF[0] if lastF else None, lastF[1] if lastF else '')
            w, d, q2 = a; tape[pos] = w; pos += d; q = q2
            if w == 1 and pos - d > hi: hi = pos - d
        if pendingE is not None: stats['end_before_wall'] += 1
    print(stats)


if __name__ == '__main__':
    main()
