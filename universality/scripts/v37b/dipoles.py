"""v37b-mean2.md section 1: sector-preserving defects (dipoles) in a mean-2 domain.

A unit of the field Delta = A_ref - A_pert (v37b-medium.md section 2) is an s
moved by one group: +1 at i moves an s from group i to i + 1, -1 at i moves
one from i + 1 to i.  The reference is n copies of a placed domain (it cycles
with period 1, lag n*B = 0 mod P), the perturbed run the same word with units
added.  `track` returns the outcome and, per generation, the support of Delta
with its values.

    python3 dipoles.py QS B NCOPIES GENS
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m2core import run as _run  # noqa: E402


def gens(qs, groups, tail, p0, ngen, cap=200000):
    return _run(qs, groups, tail, p0, ngen, cap)
from walls import placed  # noqa: E402


def delta(ref, per):
    """Support of A_ref - A_per as (position, value), or None if lengths differ."""
    if len(ref) != len(per):
        return None
    out, A, B = [], 0, 0
    for i, (x, y) in enumerate(zip(ref, per)):
        A += x
        B += y
        if A != B:
            out.append((i, A - B))
    return out


def add_units(word, units):
    """units: list of (i, sign).  Returns the word or None if a goes negative."""
    w = list(word)
    for i, s in units:
        if s > 0:
            w[i] -= 1
            w[i + 1] += 1
        else:
            w[i] += 1
            w[i + 1] -= 1
    if min(w) < 0:
        return None
    return w


def track(qs, word, tail, p0, units, ngen):
    w = add_units(word, units)
    if w is None:
        return None
    ref, rend = gens(qs, list(word), tail, p0, ngen)
    per, pend = gens(qs, w, tail, p0, ngen)
    hist = []
    for g in range(min(len(ref), len(per))):
        hist.append(delta(ref[g][1], per[g][1]))
    return pend, hist


def speed(hist):
    """Mean displacement per generation of the leftmost unit, over the run."""
    pts = [(g, h[0][0]) for g, h in enumerate(hist) if h]
    if len(pts) < 2:
        return None
    (g0, x0), (g1, x1) = pts[0], pts[-1]
    return (x1 - x0) / (g1 - g0) if g1 > g0 else None


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    B, n, ngen = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    doms = placed(qs, B)
    seen = set()
    for u, p, m in doms:
        key = (u, p)
        if key in seen:
            continue
        seen.add(key)
        word = list(u) * n
        res = Counter()
        live = []
        for i in range(B * (n // 2 - 1), B * (n // 2)):
            for s in (1, -1):
                r = track(qs, word, m, p, [(i, s)], ngen)
                if r is None:
                    continue
                end, hist = r
                res[(s, end[0])] += 1
                if end[0] in ('run', 'cycle'):
                    live.append((i % B, s, end[0], speed(hist), [len(h) if h is not None else None for h in hist[::max(1, ngen // 8)]]))
        print(''.join(map(str, u)), 'p', p, 'tail', m, dict(res))
        for x in live[:8]:
            print('    ', x)
