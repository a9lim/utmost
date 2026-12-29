"""Every two-mirror ping-pong the catalogue allows, and its turn ratio.

A cavity is a slow left mirror L and a slow right mirror R with a signal
bouncing between them: a right-mover a leaves L, meets R and comes back as
a left-mover b, which meets L and leaves again as a.  Over one turn the
mirrors move with their own speeds and the width w (between the mirrors'
world lines, measured when the signal leaves L) maps to

    w' = lam * w + const,   lam = (a - vL)(vR - b) / ((a - vR)(vL - b)),

the exact kinematics of straight world lines (the constant is the
mirrors' jumps at their collisions).  lam < 1: the mirrors approach and
the cavity closes in finitely many turns unless the turn is exact at a
fixed point; lam = 1: vL = vR, a spaceship; lam > 1: the cavity widens.

In the phase-exact model a turn fires only on its classes: the class of
each collision is the width mod the pair's lattice, so with lam = p/q in
lowest terms a turn needs q | (w - w*) and the q-adic valuation of w - w*
falls by one per turn: v_q(w - w*) + O(1) turns at most when q > 1.  A
perpetual exact cavity needs q = 1: lam an integer (>= 2, widening) or 1.

Here the mirrors and signals are read off the catalogue at the level of
speeds: a rule X + Y -> products is a reflection at a mirror of speed v
when one input and one product have speed v (the mirror, possibly changed
in type), the other input is a signal arriving and some product is a
signal leaving the other way.  Every pair of a right-mirror reflection
(a in, b out) and a left-mirror reflection (b in, a out) with the same
signal speeds is a kinematic cavity; its lam is printed, the integer ones
flagged.

    python3 -I mirrors.py CAT.pkl ...
"""
import os
import sys
from fractions import Fraction
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
import lex                    # noqa: E402
import wl                     # noqa: E402


def speed(m, n):
    if n == 'W':
        return None
    pt, px = m.per(n)
    return Fraction(px, pt)


if __name__ == '__main__':
    pk = sys.argv[1:]
    m = wl.Model(pk)
    rules = lex.compound_rules(pk)
    # right-mirror reflections: signal a (right-mover) arrives from the left,
    # mirror R is the right input; out: mirror (same speed) and a left-mover b
    right = defaultdict(set)   # (a, b, vR) -> rule heads
    left = defaultdict(set)    # (b, a, vL) -> rule heads
    for head, x, y, prods in rules:
        if 'W' in (x, y) or 'W' in prods:
            continue
        sx, sy = speed(m, x), speed(m, y)
        sp = [speed(m, p) for p in prods]
        # x is the signal a (faster than y), y the mirror R
        if sy in sp and sx > sy:
            for b in set(sp):
                if b < sy:
                    right[(sx, b, sy)].add(head)
        # y is the signal b (slower than x), x the mirror L
        if sx in sp and sy < sx:
            for a in set(sp):
                if a > sx:
                    left[(sy, a, sx)].add(head)
    out = []
    for (a, b, vR), rh in right.items():
        for (b2, a2, vL), lh in left.items():
            if b2 != b or a2 != a:
                continue
            lam = (a - vL) * (vR - b) / ((a - vR) * (vL - b))
            out.append((lam, a, b, vL, vR, len(rh), len(lh), sorted(rh)[:2], sorted(lh)[:2]))
    out.sort(key=lambda t: (-(t[0].denominator == 1), -t[0]))
    print('%d right-mirror speed patterns, %d left, %d cavities' % (len(right), len(left), len(out)))
    for lam, a, b, vL, vR, nr, nl, rh, lh in out:
        tag = 'INTEGER' if lam.denominator == 1 else ''
        print('lam %-7s %-8s a %-5s b %-6s vL %-6s vR %-6s  (%d right rules, %d left)  e.g. %s | %s' % (
            lam, tag, a, b, vL, vR, nr, nl, rh[0], lh[0]))
