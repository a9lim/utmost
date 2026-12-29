"""decor.py with the fourth symbol X a persistent *0* cell (vals 0010): the
pass reads X mid-row and carries on.  Value-0 writes (A1: A reads 0; C2: C
reads 1; AX) may write 1 or X; BX, CX write a 1 cell (the mark dies) or
halt; AX may also halt.  The new wall is a 1 cell, so marks are made only
mid-row, plus an optional pad X past the wall (B_ = 2RA, A_ = XLD, as
R110D63's pad; the next pass reads it in B or C).  DM keeps, erases or halts.
"""
import sys, itertools
sys.path[:0] = ['../wall', '../engine']
from d63fast import step
from decor import battery

def run(cfg, x, R):
    a1, c2, ax, bx, cx, pad, dm = cfg
    m = 0  # marks on 0 cells; bit -1 (the pad) is kept separately
    p = 0
    for r in range(R):
        A = ~(x >> 1); B = (x >> 1) & ~(x >> 2); C = (x >> 1) & (x >> 2)
        span = (1 << (x.bit_length() + 2)) - 1
        zero = ~x & span
        h = 0
        if ax == 'H': h |= A & m
        if bx == 'H': h |= B & m
        if cx == 'H': h |= C & m
        if h: return 'halt'
        if p and ((x >> 1) & 1 and bx == 'H' or (not (x >> 1) & 1) and False): pass
        # the pad is read after the wall, in B (wall after a 0) or C
        if p:
            e = bx if not (x >> 1) & 1 else cx
            if e == 'H': return 'halt'
        nm = 0
        if a1: nm |= A & zero & ~m
        if ax == 'X': nm |= A & m
        if c2: nm |= C & x
        nm = (nm << 1) & ~step(x) & (span << 1)
        nm &= ~1
        x = step(x)
        if dm == 'H' and nm: return 'halt'
        if dm == 'E': nm = 0
        m = nm
        p = pad  # every round pads again (A_ is the only turn after a pad)
    return 'done'

def configs():
    for a1, c2 in itertools.product((0, 1), repeat=2):
        for ax in 'SXH':
            for bx in 'SH':
                for cx in 'SH':
                    for pad in (0, 1):
                        for dm in 'KEH':
                            yield (a1, c2, ax, bx, cx, pad, dm)

if __name__ == '__main__':
    quiet, hits = battery()
    n = nq = 0; surv = []
    for cfg in configs():
        n += 1
        if any(run(cfg, x, 150) != 'done' for x in quiet): continue
        nq += 1
        d = sum(run(cfg, x, 400) == 'halt' for nm, j, g, x in hits if nm != 'A')
        a = sum(run(cfg, x, 400) == 'halt' for nm, j, g, x in hits if nm == 'A')
        if d and not a: surv.append((cfg, d))
    print('configs', n, 'quiet survivors', nq, 'survivors', surv)
