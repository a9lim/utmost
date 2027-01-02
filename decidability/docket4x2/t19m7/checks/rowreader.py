"""Look for a last program R such that P(G^d R) = S R y."""

from row import *
from flex import p, g
from check_sister import jopen
from itertools import product
from collections import Counter
import sys


def through(v, k=2, i=0, j=0):
    u = g(i, j)
    a = u * k
    y = jopen(a + v)
    if not y or not y.startswith(S):
        return
    return y[len(S) :]


def first(q):
    if not jopen(q):
        return
    l, r = 0, len(q)
    while l + 1 < r:
        m = (l + r) // 2
        if jopen(q[:m]):
            r = m
        else:
            l = m
    return q[:r]


def graph(i, j, d, n):
    c = Counter()
    e = {}
    u = g(i, j)
    seen = set()

    def step(x):
        for k in range(10):
            r = first(x)
            if not r or r in seen:
                return
            seen.add(r)
            for t in range(1, d + 1):
                v = through(r, t, i, j)
                if not v:
                    continue
                if v.startswith(r):
                    print("YES", i, j, t, r, v[len(r) :], flush=True)
                    return (r, t)
                while v.startswith(u):
                    v = v[len(u) :]
                x = v
                if v not in seen and first(v):
                    q = step(v)
                    if q:
                        return q
            if r == x:
                return

    def gen(x, k):
        if jopen(x):
            return step(x)
        if k:
            for a in "01":
                t = gen(x + a, k - 1)
                if t:
                    return t

    return gen("", n), len(seen)


if __name__ == "__main__":
    for i in range(4):
        for j in range(4):
            print(i, j, graph(i, j, *map(int, sys.argv[1:])), flush=True)
