"""Additive ranks by linear programming, for exploration.

Reads a certificate dumped by `docket --dump` and looks for a list of additive
levels: a weight for every class, for every (left state, symbol) and for every
(right state, symbol), with the value of a configuration the sum of its class
weight and the weights of all its cells. A level has to be weak on every live
class transition and strict on at least one; the strict ones are then dropped.
Each level is one linear programme (maximise the number of strict
transitions), so the weights are not bounded as the SAT search's are.

usage: lprank.py DUMP
"""
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

from tm import parse


def load(path):
    lines = open(path).read().split("\n")
    spec = lines[0]
    m, n, kl, kr = map(int, lines[1].split())
    dl = list(map(int, lines[2].split()))
    dr = list(map(int, lines[3].split()))
    nonhalt = [c == "1" for c in lines[4]]
    return spec, m, n, kl, kr, dl, dr, nonhalt


def transitions(spec, m, n, kl, kr, dl, dr, nonhalt):
    t = parse(spec)
    cls = lambda a, q, s, b: ((a * m + q) * n + s) * kr + b
    out = []
    for q in range(m):
        for s in range(n):
            if t[q][s] is None:
                continue
            w, d, q2 = t[q][s]
            if d == "R":
                for a in range(kl):
                    a2 = dl[a * n + w]
                    for b2 in range(kr):
                        for x in range(n):
                            b = dr[b2 * n + x]
                            src, dst = cls(a, q, s, b), cls(a2, q2, x, b2)
                            if not nonhalt[src] and not nonhalt[dst]:
                                # value: w[src] + R[b2,x]  >=  L[a,w] + w[dst]
                                out.append((src, dst, ("L", a * n + w), ("R", b2 * n + x)))
            else:
                for a2 in range(kl):
                    for x in range(n):
                        a = dl[a2 * n + x]
                        for b in range(kr):
                            b2 = dr[b * n + w]
                            src, dst = cls(a, q, s, b), cls(a2, q2, x, b2)
                            if not nonhalt[src] and not nonhalt[dst]:
                                out.append((src, dst, ("R", b * n + w), ("L", a2 * n + x)))
    return out


def level(live, nc, nl, nr):
    """Maximise the number of strict transitions; returns the strict set."""
    nv = nc + nl + nr
    nt = len(live)
    A = lil_matrix((nt, nv + nt))
    for i, (src, dst, near, far) in enumerate(live):
        # w[src] + far - near - w[dst] - delta >= 0   ->  -(...) <= 0
        A[i, src] -= 1
        A[i, dst] += 1
        A[i, nc + (0 if far[0] == "L" else nl) + far[1]] -= 1
        A[i, nc + (0 if near[0] == "L" else nl) + near[1]] += 1
        A[i, nv + i] = 1
    c = np.zeros(nv + nt)
    c[nv:] = -1
    bounds = [(0, None)] * nv + [(0, 1)] * nt
    bounds[nc + 0] = (0, 0)       # left state 0 reading a blank
    bounds[nc + nl + 0] = (0, 0)  # right state 0 reading a blank
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(nt), bounds=bounds, method="highs")
    if res.status != 0:
        return None, None
    delta = res.x[nv:]
    return [i for i in range(nt) if delta[i] > 1e-7], res.x[:nv]


def main():
    spec, m, n, kl, kr, dl, dr, nonhalt = load(sys.argv[1])
    live = transitions(spec, m, n, kl, kr, dl, dr, nonhalt)
    nc, nl, nr = len(nonhalt), kl * n, kr * n
    print(f"{spec}: sides {kl}x{kr}, {len(live)} transitions")
    k = 0
    while live:
        strict, x = level(live, nc, nl, nr)
        if not strict:
            break
        k += 1
        gone = set(strict)
        print(f"  level {k}: strict on {len(strict)} of {len(live)}; largest weight {x.max():.2f}")
        live = [t for i, t in enumerate(live) if i not in gone]
    print("ADDITIVE RANK" if not live else f"stuck with {len(live)} left", f"after {k} levels")


if __name__ == "__main__":
    main()
