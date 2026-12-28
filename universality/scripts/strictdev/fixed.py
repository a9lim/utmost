"""Packets that write themselves: fixed points of one program cycle.

Notes: ../../strict-device.md, section 2. A packet is the live values of the
cycle in program order with runs of zeros, `0^c0 l1 0^c1 ... ln 0^cn`, of
total length (sum of 2a+1) exactly the cycle. It is a fixed point when
reading it from the start of the cycle writes it again. A cycle with two
fixed points holds a bit.

    python3 fixed.py            # a few seconds
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from numform import trace  # noqa: E402


def compositions(s, parts):
    if parts == 1:
        yield (s,)
        return
    for a in range(s + 1):
        for rest in compositions(s - a, parts - 1):
            yield (a,) + rest


def packet(ls, cs):
    out = [0] * cs[0]
    for l, c in zip(ls, cs[1:]):
        out += [l] + [0] * c
    return out


def fixed_points(ks):
    P = len(ks)
    ls = [k for k in ks if k]
    s = P - sum(2 * l + 1 for l in ls)
    if s < 0:
        return []
    found = []
    for cs in compositions(s, len(ls) + 1):
        q = packet(ls, cs)
        t = trace(ks, q)
        if t != 'halt' and [v for v, _, _ in t] == q:
            found.append(cs)
    return found


def survey(P_max=27, n_max=3, l_max=4):
    """Small programs, live entries at the first position and n-1 others."""
    multi = []
    for P in range(3, P_max + 1):
        for n in range(1, n_max + 1):
            for pos in itertools.combinations(range(1, P), n - 1):
                for vals in itertools.product(range(1, l_max + 1), repeat=n):
                    ks = [0] * P
                    for x, v in zip((0,) + pos, vals):
                        ks[x] = v
                    if 3 * sum(vals) != P:
                        continue
                    f = fixed_points(ks)
                    if len(f) >= 2:
                        multi.append((ks, f))
    return multi


if __name__ == '__main__':
    multi = survey()
    print(f'{len(multi)} small programs with two or more fixed packets')
    for ks, f in multi[:12]:
        live = [(x, k) for x, k in enumerate(ks) if k]
        print(f'  P={len(ks)} live (pos, k) {live}: zero runs {f}')
