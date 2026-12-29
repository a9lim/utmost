"""The swap layout's write end: an X-world tape, a stream of single data A's
and a uniform stream of blanks (F or E4), in the cascade model and in the
exact CA.

Datum j has phi j*g (datum 0 rightmost).  The tape is the word `word`
(phase differences), datum 0 at class c1 against its first Ebar.  Blank k
has phase P_B0 + k*gB, with P_B0 = u0 + cB0, u0 datum 0's position after
the tape (so cB0 is datum 0's class at blank 0).

python3 fifo.py F|E4 c1 g word nD cB0 gB [exact]
"""
import os
import sys
import tlib
import xducer
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'supply'))
import cascade  # noqa: E402


def layout(blank, c1, g, word, nD, cB0, gB, nB=None):
    nB = nB if nB is not None else nD + 2
    P = [c1]
    for d in word:
        P.append(P[-1] + d)
    # datum 0's exit position
    s, out = None, None
    c = c1 % 84
    u = 0
    pos = 0
    for i, Pi in enumerate(P):
        c = (Pi - u) % 84
        if c not in xducer.EPS:
            raise ValueError('datum 0 dies at Ebar %d' % i)
        u += xducer.EPS[c]
    PB0 = u + cB0
    blanks = [PB0 + k * gB for k in range(nB)]
    return P, blanks


def model(blank, c1, g, word, nD, cB0, gB, nB=None):
    P, blanks = layout(blank, c1, g, word, nD, cB0, gB, nB)
    cas = cascade.Cascade([('Ebar', x % cascade.MOD) for x in P]
                          + [(blank, x % cascade.MOD) for x in blanks])
    for j in range(nD):
        q = cas.feed(j * g)
        if cas.bad:
            return ('bad', j, cas.bad), cas.objs
        if q is not None:
            return ('A escaped', j), cas.objs
    return ('ok',), cas.objs


def exact(blank, c1, g, word, nD, cB0, gB, nB=None, gapE=60, gapB=70):
    P, blanks = layout(blank, c1, g, word, nD, cB0, gB, nB)
    spec = [('A', (nD - 1 - k) * g, 0) for k in range(nD)]
    spec += [('Ebar', P[0] % 84, 60)] + [('Ebar', x % 84, gapE) for x in P[1:]]
    m = tlib.m_of(blank)
    spec += [(blank, x % m, gapB) for x in blanks]
    items, t0 = tlib.build(spec)
    span = items[-1][1][1] - items[0][1][1]
    T = int(span / 0.75) + 800
    out, ok = tlib.run(items, t0, T)
    return out, ok


def words(objs):
    """Names, and d's of the Ebar run (phase differences mod 84)."""
    eb = [P for n, P in objs if n == 'Ebar']
    return [n for n, P in objs], [(b - a) % 84 for a, b in zip(eb, eb[1:])]


if __name__ == '__main__':
    blank = sys.argv[1]
    c1, g = int(sys.argv[2]), int(sys.argv[3])
    word = [int(z) for z in sys.argv[4].split(',')] if sys.argv[4] != '-' else []
    nD, cB0, gB = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    r, objs = model(blank, c1, g, word, nD, cB0, gB)
    print('model:', r, words(objs))
    if sys.argv[8:9] == ['exact']:
        out, ok = exact(blank, c1, g, word, nD, cB0, gB)
        print('exact (settled=%s):' % ok, words(out))
