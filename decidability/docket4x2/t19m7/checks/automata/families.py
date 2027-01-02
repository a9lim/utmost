"""Finite samples of true calls for structured deterministic additive automata."""

from collections import Counter
import itertools, json, os, sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from calls import H, leading, valid, edges, sample
from functools import lru_cache


def auto(start, fun):
    keys = [start]
    index = {start: 0}
    out = []
    for q in keys:
        step = []
        for c in (0, 1):
            t = fun(q, c)
            if t not in index:
                index[t] = len(keys)
                keys.append(t)
            step.append(index[t])
        out.append(tuple(step))
    return tuple(out)


def product(a, b):
    return auto((0, 0), lambda q, c: (a[q[0]][c], b[q[1]][c]))


def counter(bitmask, mod):
    return auto(0, lambda q, c: (q + ((bitmask >> c) & 1)) % mod)


def window(n):
    return auto(0, lambda q, c: (q * 2 + c) % (2**n))


def gap(d, mod, ones):
    # State 0..d+mod-1 records a current digit run. Forget when seeing the other bit.
    return auto(0, lambda q, c: (q + 1 if q + 1 < d + mod else d) if c == ones else 0)


def runs(d, mod):
    # Remember current bit and first clipped or periodic run length.
    def step(q, c):
        if q[0] != c:
            return (c, 1)
        return (c, q[1] + 1 if q[1] + 1 < d + mod else d)

    return auto((0, 0), step)


def separated(d, mod, bitmask, h, bit):
    # Count completed runs of the selected lengths modulo h.
    def step(q, c):
        n, j = q
        if c == bit:
            return (n + 1 if n + 1 < d + mod else d, j)
        return (0, (j + ((bitmask >> n) & 1)) % h)

    return auto((0, 0), step)


def tries():
    seen = set()
    for b in (0, 1):
        for d, mod in ((2, 2), (3, 2), (1, 3), (1, 4)):
            for mask in range(1, 2 ** (d + mod - 1)):
                for h in (2, 3):
                    a = separated(d, mod, mask * 2, h, b)
                    for k in [0, 2, 3, 4, 5]:
                        t = product(a, window(k))
                        if t not in seen:
                            seen.add(t)
                            yield ("gap", b, d, mod, mask, h, k), t
    for bitmask in (1, 2, 3):
        for m in (2, 3, 4, 5):
            a = counter(bitmask, m)
            for d, mod in ((1, 2), (2, 2), (3, 2), (4, 2), (3, 4)):
                b = runs(d, mod)
                for k in [0, 2, 3, 4, 5]:
                    t = product(a, product(b, window(k)))
                    if t not in seen:
                        seen.add(t)
                        yield ("both", bitmask, m, d, mod, k), t
    for m in range(3, 24):
        for b in (2, 3, -1):
            a = auto(0, lambda q, c: (b * q + c) % m)
            for k in (0, 1, 2, 3):
                t = product(a, window(k))
                if t not in seen:
                    seen.add(t)
                    yield ("mod", b, m, k), t


def stages():
    root = Path(__file__).resolve().parents[1]
    s = set()
    for name in ("pattern_full6", "run_exact4", "run_short6", "run_weak_bits10", "pattern_full10"):
        for line in (root / (name + ".tsv")).read_text().splitlines():
            _, a, b = line.split()
            assert valid(a, b)
            s.add((a, b))
        if name in ("run_short6", "pattern_full10"):
            yield sorted(s)
    yield sorted(s | set(sample()))


def matrix(data, tr, rtl=True):
    # One column per edge weight. Absorb arbitrary end costs into the edges.
    @lru_cache(12000)
    def vec(w):
        s = 0
        row = Counter()
        for c in reversed(w) if rtl else w:
            b = ord(c) - 48
            row[2 * s + b] += 1
            s = tr[s][b]
        return row

    seen = set()
    rows = []
    ii = []
    jj = []
    dd = []
    for w, x in data:
        a = vec(w).copy()
        a.subtract(vec(x))
        h = frozenset((k, v) for k, v in a.items() if v)
        if h in seen:
            continue
        if not h or frozenset((k, -v) for k, v in h) in seen:
            return None
        seen.add(h)
        for k, v in h:
            ii.append(len(rows))
            jj.append(k)
            dd.append(v)
        rows.append((w, x))
    return coo_matrix((dd, (ii, jj)), shape=(len(rows), 2 * len(tr))).tocsr(), rows


def fit(data, tr, rtl=True):
    z = matrix(data, tr, rtl)
    if z is None:
        return
    m, rows = z
    r = linprog(
        np.zeros(m.shape[1]),
        A_ub=-m,
        b_ub=-np.ones(m.shape[0]),
        bounds=(None, None),
        options={"time_limit": 4},
    )
    if r.success:
        return r.x
    if r.status != 2:
        print("unknown", len(tr), r.status, flush=True)


def explore(rtl):
    s = list(stages())
    count = Counter()
    for key, t in tries():
        count[0] += 1
        for i, d in enumerate(s):
            v = fit(d, t, rtl)
            if v is None:
                break
            count[i + 1] += 1
            if i >= 1:
                print("fit", i, key, len(t), flush=True)
        if count[0] % 200 == 0:
            print("stats", count, flush=True)
    print("done", count)


if __name__ == "__main__":
    explore(sys.argv[1] == "R")
