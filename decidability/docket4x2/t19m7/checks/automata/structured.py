"""Refute whole families of counters and windows by exact positive dependencies."""

import warnings
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import vstack
from families import tries, stages, matrix, valid
import sys

warnings.filterwarnings("ignore", category=OptimizeWarning)


def refines(big, small):
    if len(big) < len(small):
        return False
    image = [-1] * len(big)
    image[0] = 0
    for i, (l, r) in enumerate(big):
        assert image[i] != -1
        for to, u in ((l, 0), (r, 1)):
            y = small[image[i]][u]
            if image[to] not in (-1, y):
                return False
            image[to] = y
    return True


def maximal():
    out = []
    for k, t in sorted(tries(), key=lambda x: -len(x[1])):
        for j, s in out:
            if refines(s, t):
                break
        else:
            out.append((k, t))
    return out


def exact(m, r, rows):
    use = np.where(r > 1.0e-9)[0]
    if not len(use):
        return None
    b = m[use].toarray().T.tolist()
    piv = {}
    for row in b:
        while any(row):
            p = next(i for i, v in enumerate(row) if v)
            if p not in piv:
                piv[p] = row
                break
            q = piv[p]
            row = [v * q[p] - w * row[p] for v, w in zip(row, q)]
            g = gcd(*row)
            if g > 1:
                row = [v // g for v in row]
    if len(piv) != len(use) - 1:
        return None
    x = [1] * len(use)
    for p in sorted(piv, reverse=True):
        row = piv[p]
        x[p] = -sum(r * y for r, y in zip(row[p + 1 :], x[p + 1 :])) / Fraction(row[p])
    d = lcm(*(f.denominator for f in x))
    cc = [(int(f * d), *rows[i]) for i, f in zip(use, x)]
    if not all(c > 0 for c, _, _ in cc):
        return None
    return cc


def dual(data, t, rtl, method="highs-ds", lim=1):
    z = matrix(data, t, rtl)
    if z is None:
        return []
    m, rows = z
    a = vstack([m.T, np.ones((1, len(rows)))])
    b = [0] * m.shape[1] + [1]
    result = linprog(
        np.zeros(len(rows)),
        A_eq=a,
        b_eq=b,
        method=method,
        options={"time_limit": lim, "threads": 1},
    )
    if result.success:
        return exact(m, result.x, rows)
    return None


def verify(t, rtl, c):
    total = Counter()
    for k, w, x in c:
        assert k > 0 and valid(w, x)
        for a, b in [(k, w), (-k, x)]:
            q = 0
            for z in reversed(b) if rtl else b:
                total[(q, z)] += a
                q = t[q][int(z)]
    assert not any(total.values())


if __name__ == "__main__":
    rtl = sys.argv[1] == "R"
    ms = maximal()
    print("maximal", len(ms), flush=True)
    s = list(stages())[:2]
    base = [tuple(l.split()) for l in open("ordered_" + sys.argv[1] + ".txt")]
    hard = [tuple(l.split()) for l in open(sys.argv[2])]
    assert all(valid(w, x) for data in s + [base, hard] for w, x in data)
    s += [base[:220] + hard[:900], base[:980] + hard[:2000], base[:1100] + hard[:4800]]
    cnt = Counter()
    for i, (k, t) in enumerate(ms):
        for j, d in enumerate(s):
            c = dual(d, t, rtl, method="highs-ipm" if j in (2, 4) else "highs-ds", lim=1.5)
            if c is not None:
                if c:
                    verify(t, rtl, c)
                cnt[j] += 1
                break
        else:
            cnt[-1] += 1
            print("miss", i, len(t), k, flush=True)
        if i % 50 == 0:
            print("at", i, cnt, flush=True)
    print("final", cnt, flush=True)
