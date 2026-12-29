"""The crossing transducer, read off the A + Ebar table.

A tape of Ebars is the word of phase differences d_i = P_{i+1} - P_i
(mod 84; each d = 7 mod 14).  An A whose class at an Ebar is c (P - p mod
84) crosses iff c in S = {10, 24, 66, 80}, shifting by eps(c), and (imprint
lemma) leaves that Ebar at its own new position - 217.  So with state
s = c - eps(c) (mod 84) after an Ebar, the class at the next one is
s + d, and the A rewrites d as eps(s + d).  Entry state for an A whose gap
to the previous crosser is g: s0 = 35 - g, with d_1 the previous
crosser's shift at char 1.

python3 xducer.py      # prints the table
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'supply'))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
import cascade  # noqa: E402

TAB = cascade.table('Ebar')
EPS = {c: TAB[c][1] for c in TAB if TAB[c][1] is not None}
D = [7, 21, 35, 49, 63, 77]
STATES = [3, 17, 31, 45, 59, 73]


def step(s, d):
    c = (s + d) % 84
    if c not in EPS:
        return None
    return (c - EPS[c]) % 84, EPS[c]


def cross(s, word):
    """Run an A in state s over a word of d's: (final state, new word) or
    (None, index where it dies)."""
    out = []
    for i, d in enumerate(word):
        r = step(s, d)
        if r is None:
            return None, i
        s, e = r
        out.append(e)
    return s, out


if __name__ == '__main__':
    # check the imprint lemma on the table
    for c, (prods, eps, ok) in sorted(TAB.items()):
        if eps is not None:
            (n, r), = prods
            assert n == 'Ebar' and (r - eps) % 84 == 35, (c, prods, eps)
    print('imprint lemma holds: Ebar ends at the A + 35 (mod 84) in every crossing class')
    print('state\\d ' + ' '.join('%8d' % d for d in D))
    for s in STATES:
        row = []
        for d in D:
            r = step(s, d)
            row.append('    dead' if r is None else '%3s->%-3d' % ({59: 'X', 3: 'Y'}.get(r[0], r[0]), r[1]))
        print('%5s   ' % {59: 'X=59', 3: 'Y=3'}.get(s, s) + ' '.join(row))
