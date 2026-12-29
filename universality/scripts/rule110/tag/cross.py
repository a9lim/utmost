"""Exact-CA check of the crossing transducer.

A tape of Ebars with phase differences `word` (d_i = P_{i+1} - P_i mod 84)
and a stream of nA single A's, uniform gap g (exact phi), the rightmost A
at class c1 against the first Ebar.  The transducer predicts, A by A, which
Ebar it dies at or the word it leaves; the run is the exact CA (st.Field).

python3 cross.py c1 g nA d1,d2,...
"""
import sys
import tlib
import xducer


def predict(c1, g, nA, word):
    """Per A: ('cross', new word) or ('dies', index).  Stops at the first
    death (the debris is outside the model)."""
    P1 = c1                                 # first A at phi 0
    p = 0
    res = []
    for k in range(nA):
        c = (P1 - p) % 84
        if c not in xducer.EPS:
            res.append(('dies', 0))
            return res, word
        e1 = xducer.EPS[c]
        s = (c - e1) % 84
        s, out = xducer.cross(s, word)
        if s is None:
            res.append(('dies', out + 1))
            return res, word
        # new tape: char 1 imprinted at p + e1 - 217; differences out
        P1 = p + e1 - 217
        word = out
        res.append(('cross', tuple(word)))
        p += g                                # next A is g further left (larger phi)
    return res, word


def exact(c1, g, nA, word, gapE=40, T=None):
    # A's left to right: phi (nA-1) g, ..., g, 0
    spec = [('A', (nA - 1 - k) * g, 0) for k in range(nA)]
    P = c1
    spec.append(('Ebar', P % 84, 60))
    for d in word:
        P += d
        spec.append(('Ebar', P % 84, gapE))
    items, t0 = tlib.build(spec)
    span = items[-1][1][1] - items[0][1][1]
    T = T or int(span / 0.9) + 600
    out, ok = tlib.run(items, t0, T)
    return out, ok


if __name__ == '__main__':
    c1, g, nA = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    word = [int(z) for z in sys.argv[4].split(',')]
    res, w = predict(c1, g, nA, word)
    print('predicted:', res[-1], 'after', len(res), 'A')
    out, ok = exact(c1, g, nA, word)
    print('exact (settled=%s):' % ok, [n for n, p in out])
    eb = [p for n, p in out if n == 'Ebar']
    print('  Ebar differences:', [(b - a) % 84 for a, b in zip(eb, eb[1:])])
    print('  A count:', sum(1 for n, p in out if n == 'A'))
