"""T21 `1LB---_0RC0LD_0RD1RC_1LA0LB` (the pair counter): parse sides and counter features.

    t21.py [WL WR [SECONDS]]

Left (read from the far left): the parity of the run of 1s next to the head; feature
`Pt = 2^floor(r/2) - 1` for that run r. Right (read from the far right): blanks, the top run
(odd/even so far), then below it the top run's parity and the parity of the cells read since the
top; features `VT` and `VS`, the complement values (most significant first) of the pairs aligned
with the top and of those shifted by a cell, each pair's digit read off its cell nearer the head.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe  # noqa: E402

SPEC = '1LB---_0RC0LD_0RD1RC_1LA0LB'
CLOSED = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sets', 't21.ctr')

KL = 2
DL = [0, 1, 0, 0]   # E: 0 -> E, 1 -> O; O: 0 -> E, 1 -> E


def lrules(F):
    F.add('Pt', lambda a, x, a2, I: {} if x == 0 else ({I['Pt']: 1} if a == 0 else {I['Pt']: 2, 0: 1}))


# right: 0 Z, 1 T_odd, 2 T_even, 3 + 2g + pi  (count parity pi of the cells read since the top)
Z, TO, TE = 0, 1, 2
def gp(g, p): return 3 + 2 * g + p
KR = 7
DR = [None] * (KR * 2)
DR[Z * 2 + 0], DR[Z * 2 + 1] = Z, TO
DR[TO * 2 + 0], DR[TO * 2 + 1] = gp(1, 0), TE
DR[TE * 2 + 0], DR[TE * 2 + 1] = gp(0, 1), TO
for g in (0, 1):
    for p in (0, 1):
        DR[gp(g, p) * 2 + 0] = DR[gp(g, p) * 2 + 1] = gp(g, 1 - p)


def parity(b):
    """Parity of the number of cells read since (and including) the top's last 1, in state b."""
    return {Z: None, TO: 1, TE: 0}.get(b, None) if b < 3 else (b - 3) % 2


def rrules(F):
    def vt(b, x, b2, I):
        if b == Z and x == 0:
            return {}
        p2 = parity(b2)
        if p2 == 0:          # a top-aligned pair completes
            out = {I['VT']: 2}
            if x == 0:
                out[0] = 1
            return out
        return {I['VT']: 1}

    def vs(b, x, b2, I):
        if b == Z and x == 0:
            return {}
        p2 = parity(b2)
        if p2 == 1:          # a shifted pair completes (the first one is blank + the top cell)
            out = {I['VS']: 2}
            if x == 0:
                out[0] = 1
            return out
        return {I['VS']: 1}
    F.add('VT', vt)
    F.add('VS', vs)


if __name__ == '__main__':
    wl, wr, sec = (list(map(int, sys.argv[1:4])) + [1, 1, 120][len(sys.argv[1:4]):])[:3]
    cache = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/t21.part.%d.%d' % (wl, wr)
    c, live, ok = cpipe.run2(SPEC, CLOSED, (KL, DL), (KR, DR), lrules, rrules, wl, wr, sec, cache=cache)
    print('RANK' if ok else 'left %d' % len(live))
    for t in live[:40]:
        print('  ', cpipe.show(c, t, c.wl, c.wr))
