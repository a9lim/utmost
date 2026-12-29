"""Section 5: walls between mean-2 domains.

Each domain of domains.py is used in a rotation and phase at which it is its
own image.  A word is n1 copies of one domain followed by n2 of another
whose phase continues the first's (p1 + n1 * B1 = p2 mod P), with the tail
the trailing s of the last domain's emission.  Runs GENS generations and
reports the outcome and, every GENS/6 generations, the length and the number
of defects (mean2_walls.defects).

    python3 walls.py QS B GENS
"""
import itertools
import sys
import os
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from domains import domains, cyc_emit  # noqa: E402
from mean2 import gens  # noqa: E402
from mean2_walls import defects  # noqa: E402


def placed(qs, B):
    """(word, phase, trailing s) for every in-place fixed rotation."""
    out = []
    for lr, lst in domains(qs, B).items():
        for p, i in lst:
            rg = list(lr[i:] + lr[:i])
            r = cyc_emit(qs, rg, p)
            out.append((tuple(rg), p, r[1]))
    return out


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    B, ngen = int(sys.argv[2]), int(sys.argv[3])
    P = len(qs)
    doms = placed(qs, B)
    single = Counter()
    for u, p, m in doms:
        out, end = gens(qs, list(u) * 6, m, p, ngen)
        single[end[0]] += 1
    print(qs, 'B', B, 'placed domains', len(doms), 'single-domain runs', dict(single))
    c = Counter()
    rows = []
    for (u1, p1, m1), (u2, p2, m2) in itertools.permutations(doms, 2):
        if set(u1) == set(u2) and sorted(u1) == sorted(u2) and u1 == u2:
            continue
        for n1, n2 in ((8, 8), (12, 4), (4, 12)):
            if (p1 + n1 * len(u1)) % P != p2:
                continue
            w = list(u1) * n1 + list(u2) * n2
            out, end = gens(qs, w, m2, p1, ngen, cap=60000)
            c[end[0]] += 1
            if end[0] in ('run', 'cap', 'cycle'):
                step = max(1, ngen // 6)
                rows.append((''.join(map(str, u1)), ''.join(map(str, u2)), n1, n2, end[0],
                             [len(x[1]) for x in out[::step]], [defects(x[1]) for x in out[::step]]))
    print('two-domain runs', dict(c))
    for r in rows[:30]:
        print('  ', r)
