"""Which (source, stage) slots can emit a pluggable single-A word at all,
by the class relation alone (no simulation).

A periodic stage of period P fed by a stream S emits per period m single
A's with gap classes summing to K, and the gaps of one period add up to the
translation -P (mod (3, 2)), as do the input's; phi(t, x) = 2t - 3x is
exact on gap vectors, so

    10 m + 14 K  =  q * Phi(S)   (mod 84)

with Phi(S) the phi-sum of one period of S and q the number of S-periods per
stage period.  Phi = 8 per front object, so Phi(S) = 8 n1 for anything made
from the front with n1 objects per period.  A target is a pluggable
primitive necklace w (closed walk in the pair digraph Gamma) repeated r
times per stage period.

For each source and target: the least q (and its r) with
q Phi(S) = r Phi(w) (mod 84), and the A ratio r |w| / (q m1) (1 = the stage
passes every A, displacing them: a modulator; < 1 a divider).  For a
modulator the displacement word has period q m1 A's and its phi steps are
14 (k'_i - k_i).

python3 -I slots.py [LMAX] [QMAX]
"""
import os
import sys
from itertools import product
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
QMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 30

# sources: name, objects eaten per period (n1), single A's per period (m1),
# word (gap classes in arrival order; None for the front itself)
SOURCES = [
    ('front', 1, None, None),
    ('E3 (1)', 3, 1, (1,)),
    ('(5)-emitter', 10, 1, (5,)),
    ('P4 (1,3)', 20, 2, (1, 3)),
    ('T3 (4,4,3)', 23, 3, (4, 4, 3)),
    ('E5 pairs', 5, None, None),
]


def prim_necklaces(m):
    seen = set()
    for w in product(range(6), repeat=m):
        c = min(w[i:] + w[:i] for i in range(m))
        if c in seen:
            continue
        seen.add(c)
        if any(c == c[d:] + c[:d] for d in range(1, m) if m % d == 0):
            continue
        yield c


def Phi(w):
    return (10 * len(w) + 14 * sum(w)) % 84


targets = []
for m in range(1, LMAX + 1):
    if m % 7 == 0:
        continue
    for w in prim_necklaces(m):
        if C.closed_walk(w):
            targets.append(w)

print('pluggable primitive necklaces, length <= %d: %d' % (LMAX, len(targets)))
for name, n1, m1, word in SOURCES:
    Ps = (8 * n1) % 84
    rows = []
    for w in targets:
        best = None
        for q in range(1, QMAX + 1):
            for r in range(1, 6 * q + 1):
                outA = r * len(w)
                # physical cap: no more A's out than in (single-A sources),
                # at most one A per front A (front, E5's pairs: 5 A's per object)
                cap = q * (m1 if m1 is not None else 5 * n1)
                if outA > cap:
                    break
                if (q * Ps - r * Phi(w)) % 84 == 0:
                    best = (q, r)
                    break
            if best:
                break
        if best is None:
            continue
        q, r = best
        outA = r * len(w)
        ratio = Fraction(outA, q * m1) if m1 is not None else Fraction(outA, 5 * q * n1)
        rows.append((q, -float(ratio), r, w, outA, ratio))
    rows.sort(key=lambda z: (z[0], z[1], len(z[3])))
    print('\n%s: n1 = %d, m1 = %s, Phi = %d   (ratio = A out / A in)' % (name, n1, m1, Ps))
    for q, _, r, w, outA, ratio in rows[:12]:
        kind = ''
        if m1 is not None:
            kind = 'modulator' if ratio == 1 else 'divider'
        print('   q=%2d (n=%3d)  word %-8s x%-2d  %2d A out per %3d in  ratio %-6s %s' % (
            q, q * n1, ''.join(map(str, w)), r, outA, q * (m1 if m1 else 5 * n1), ratio, kind))
