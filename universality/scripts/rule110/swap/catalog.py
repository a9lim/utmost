"""Two-object collision catalog with world-line bookkeeping.

collide(items, T): items left to right as (name, v); runs until the outputs
stop changing and returns the outputs [(name, v)] (v canonical, so an
output equal to an input with the same v passed through untouched).

classes(g1, g2): every collision class of right-mover g1 (left) against
left-mover g2 (right), with outputs and the displacement of same-named
outputs relative to the inputs.

python3 -I catalog.py A Ebar     # prints the table
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import st
from st import LIB, canon, klass


def place(g1, j, g2, X, gap):
    """v1 = (j, x1) for g1, v2 = (0, X) for g2, ethers consistent, x1 about
    `gap` cells left of X."""
    G1 = LIB[g1]
    x1 = X - gap
    while (x1 + 4 * j + G1.width - X) % 14:
        x1 -= 1
    return (j, x1), (0, X)


def collide(items, T, check=420, lo=None, hi=None):
    t0 = max(v[0] for g, v in items)
    f = st.Field(items, t0, margin=2 * T + 2 * check + 300)
    f.run(T)
    a = f.identify()
    f.run(check)
    b = f.identify()
    sa = sorted((n, v) for n, v, _ in a)
    sb = sorted((n, v) for n, v, _ in b)
    stable = sa == sb and all(v is not None for n, v in sa)
    return [(n, v) for n, v, _ in b], stable


def disp(g, vin, vout):
    """vout - vin as a canonical displacement for glider g."""
    return canon(g, (vout[0] - vin[0], vout[1] - vin[1]))


def classes(g1, g2, gap=60, T=None, K=None, X=0):
    G1, G2 = LIB[g1], LIB[g2]
    det = abs(G1.p * G2.d - G1.d * G2.p)
    n = det // 14 if det % 14 == 0 else det
    rel = (G1.d / G1.p) - (G2.d / G2.p)
    T = T or int((gap + 14 * (n + 2)) / max(rel, 0.05)) + 700
    K = K or (n + 2)
    seen = {}
    for j in range(G1.p):
        for k in range(K):
            v1, v2 = place(g1, j, g2, X, gap + 14 * k)
            c = klass(g1, v1, g2, v2)
            if c in seen:
                continue
            out, ok = collide([(g1, v1), (g2, v2)], T)
            seen[c] = (v1, v2, out, ok)
    return seen


def describe(g1, g2, seen):
    lines = []
    for c, (v1, v2, out, ok) in sorted(seen.items()):
        names = ' '.join(n for n, v in out) or '(nothing)'
        extra = []
        for n, v in out:
            if n == g1:
                extra.append('d%s=%s' % (g1, disp(g1, v1, v)))
            if n == g2:
                extra.append('d%s=%s' % (g2, disp(g2, v2, v)))
        lines.append('  class %-10s %-28s %s%s' % (c, names, ' '.join(extra), '' if ok else '  [unsettled]'))
    return lines


if __name__ == '__main__':
    g1, g2 = sys.argv[1], sys.argv[2]
    seen = classes(g1, g2)
    print('%s + %s: %d classes' % (g1, g2, len(seen)))
    print('\n'.join(describe(g1, g2, seen)))
