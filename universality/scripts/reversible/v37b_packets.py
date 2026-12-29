"""Packet census for V37b on one program and one coset (reversible.md section 6).

A packet X (a short word of groups, ending in t) is *safe* if every word reached
from it under every sequence of shifts of E survives DEPTH passes and grows
(v37b_coset.check, cyclic spill).  Its carry contribution at shift e is the
count of t it emits, mod P.  Within the coset structure (H = (P/h) Z_P) the
contributions at the shifts of E may differ by elements of H only:
  - delta(X, e) the same at every e: X passes the carry on (transparent);
  - delta(X, e + step) = delta(X, e) + step: X adds its read shift (a relay).
A *writer pair* is two safe packets whose contributions differ by step at
every shift.

    python3 v37b_packets.py QS E GMAX AMAX DEPTH
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import v37b_coset as V  # noqa: E402


def word(groups):
    w = []
    for a in groups:
        w += [0] * a + [1]
    return tuple(w)


def delta(qs, X, e):
    x = V.emission(X, qs, e)
    return None if x is None else sum(x) % len(qs)


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    E = tuple(int(c) for c in sys.argv[2].split(','))
    gmax, amax, depth = map(int, sys.argv[3:6])
    P = len(qs)
    step = P // len(E)
    safe = {}
    for g in range(1, gmax + 1):
        for groups in itertools.product(range(amax + 1), repeat=g):
            X = word(groups)
            if V.check(qs, E, X, depth, step):
                safe[groups] = tuple(delta(qs, X, e) for e in E)
    kinds = {'transparent': [], 'relay': [], 'other': []}
    for gr, ds in safe.items():
        diffs = {(d - ds[0]) % P for d in ds}
        if diffs == {0}:
            kinds['transparent'].append(gr)
        elif all(((ds[i] - ds[0]) - (E[i] - E[0])) % P == 0 for i in range(len(E))):
            kinds['relay'].append(gr)
        else:
            kinds['other'].append(gr)
    print('program', qs, 'coset', E, 'safe packets', len(safe),
          {k: len(v) for k, v in kinds.items()})
    for k, v in kinds.items():
        print('  ', k, v[:12])
    pairs = []
    items = list(safe.items())
    for (g0, d0), (g1, d1) in itertools.combinations(items, 2):
        if len(g0) == len(g1) and all((b - a) % P == step for a, b in zip(d0, d1)):
            pairs.append((g0, g1))
    print('  writer pairs (same number of groups, contributions step apart at every shift):', len(pairs), pairs[:12])
