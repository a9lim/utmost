"""Compose exact rules u x -> v q^k(x) as partial prefix maps."""

from triring import *
from check_joint import TEN
from bisect import bisect_left
import sys


def act(w, k):
    n = 0
    for _ in range(k):
        n += int(not w.strip("0"))
        w = q(w)
    return w, n


def solve(z, k):
    if not z:
        yield "", "", k
        return
    if not k:
        yield z, "", 0
        return
    for d in "012":
        w, m = act(d, k)
        if w.startswith(z):
            yield d, w[len(z) :], m
        elif z.startswith(w):
            for x, v, j in solve(z[len(w) :], m):
                yield d + x, v, j


def compose(a, b):
    u, v, k = a
    p, r, l = b
    if v.startswith(p):
        t, m = act(v[len(p) :], l)
        yield u, r + t, k + m
    elif p.startswith(v):
        for x, y, n in solve(p[len(v) :], k):
            t, m = act(y, l)
            yield u + x, r + t, n + m


class Index:
    def __init__(self, r):
        self.rules = {u: (u, v, k) for u, v, k in r}
        self.ss = sorted(self.rules)
        self.n = max(map(len, self.ss))

    def matches(self, v):
        for j in range(1, min(self.n, len(v)) + 1):
            p = self.rules.get(v[:j])
            if p is not None:
                yield p
                return
        for i in range(bisect_left(self.ss, v), bisect_left(self.ss, v + "3")):
            yield self.rules[self.ss[i]]

    def extend(self, a):
        for b in self.matches(a[1]):
            yield from compose(a, b)


def load(p):
    for line in open(p):
        u, v, k = line.strip().split()
        yield u, v, int(k)


def test(p, head="01102", step=2, cap=300000):
    r = list(load(p))
    db = Index(r)
    for i in range(1, 21):
        if not r:
            break
        print(
            i,
            len(r),
            min(map(len, (u for u, v, k in r))),
            max(map(len, (u for u, v, k in r))),
            flush=True,
        )
        for u, v, k in r:
            assert tw(v) + k == tw(u) + step * i, (u, v, k)
            if v.startswith(u):
                print("loop", u, v, k)
                return
        u, v, k = min(r, key=lambda t: tw(t[0]))
        print(" ", u, v, k, graph(head + u)[0], len(graph(head + u)[1]))
        r = [x for t in r for x in db.extend(t)]
        if len(r) > cap:
            print("over")
            return


if __name__ == "__main__":
    test(*sys.argv[1:])
