"""T21 with garbage-resetting counter features, over the extended closed set `sets/t21.ctr2`.

    t21b.py [WL WR [SECONDS]]

Right automaton (read from the far right): blanks; the top run (odd/even so far); below it the top
run's parity g, the parity of the cells read since the top, and the previous cell. Features `RT`,
`RS`: the complement values of the pairs in the two alignments (with the top / shifted by a cell),
most significant first, reset to 0 at a pair `01` or `10` (so each counts the clean pairs between
the head and the lowest garbage in its alignment). Left as in t21.py.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe  # noqa: E402
import t21  # noqa: E402

SPEC = t21.SPEC
CLOSED = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sets', 't21.ctr2')
KL, DL, lrules = t21.KL, t21.DL, t21.lrules

Z, TO, TE = 0, 1, 2
def st(g, p, prev): return 3 + 4 * g + 2 * p + prev
KR = 11
DR = [None] * (KR * 2)
DR[Z * 2 + 0], DR[Z * 2 + 1] = Z, TO
DR[TO * 2 + 0], DR[TO * 2 + 1] = st(1, 0, 0), TE
DR[TE * 2 + 0], DR[TE * 2 + 1] = st(0, 1, 0), TO
for g in (0, 1):
    for p in (0, 1):
        for prev in (0, 1):
            for x in (0, 1):
                DR[st(g, p, prev) * 2 + x] = st(g, 1 - p, x)


def info(b):
    """(parity of cells read, previous cell) in state b; None for Z."""
    if b == Z:
        return None
    if b == TO:
        return 1, 1
    if b == TE:
        return 0, 1
    k = b - 3
    return (k // 2) % 2, k % 2


def rrules(F):
    def make(name, completes_at):
        def rule(b, x, b2, I):
            if b == Z:
                return {}               # the first 1 read: an S pair (blank, 1), reset; nothing for T
            p, prev = info(b)
            p2 = 1 - p
            if p2 != completes_at:
                return {I[name]: 1}
            if x != prev:
                return {}
            out = {I[name]: 2}
            if x == 0:
                out[0] = 1
            return out
        return rule
    F.add('RT', make('RT', 0))
    F.add('RS', make('RS', 1))


if __name__ == '__main__':
    wl, wr, sec = (list(map(int, sys.argv[1:4])) + [1, 1, 120][len(sys.argv[1:4]):])[:3]
    cache = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/t21b.part.%d.%d' % (wl, wr)
    c, live, ok = cpipe.run2(SPEC, CLOSED, (KL, DL), (KR, DR), lrules, rrules, wl, wr, sec, cache=cache)
    print('RANK' if ok else 'left %d' % len(live))
    for t in live[:30]:
        print('  ', cpipe.show(c, t, c.wl, c.wr))
