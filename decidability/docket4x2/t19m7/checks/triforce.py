"""Look for terminal programs that hit on every data word."""

from itertools import product
from negwords import h, turn, q
from functools import lru_cache
from collections import Counter
import sys


@lru_cache(120000)
def step(r, d):
    t, x = r
    if d == "1":
        return turn(r)
    if t == "D":
        return "D", q(x)
    return turn(h(x))


def read(p, r):
    for d in p:
        r = step(r, d)
        if not r:
            return
    return r


def gens(k):
    for i in range(k + 1):
        for v in product("012", repeat=i):
            w = "".join(v)
            yield "D", w
            yield "N", w


def shortest(k, N, cap=20000):
    c = list(gens(k))
    T = [(c, "")]
    for j in range(N):
        z = []
        for a, w in T:
            for d in "01":
                m = {v for t in a if (v := step(t, d))}
                if not m:
                    print("clears", k, j + 1, w + d, flush=True)
                    return w + d
                z.append((m, w + d))
        seen = set()
        T = []
        for u, w in sorted(z, key=lambda x: len(x[0])):
            k1 = frozenset(u)
            if k1 not in seen:
                T.append((u, w))
                seen.add(k1)
            if len(T) >= cap:
                break
        print(j + 1, len(T), len(T[0][0]), T[0][1], flush=True)


def least(y, k=10, NM=False):
    for t, x in gens(k):
        if NM and t == "D":
            continue
        v = read(y, (t, x))
        if v:
            return (t, x), v


if __name__ == "__main__":
    y = shortest(*map(int, sys.argv[1:]))
    if y:
        print(y, least(y, 10))


def effect(y, r, detail=False):
    from tripending import eat

    t, x = r
    l = 0
    for i, d in enumerate(y):
        if detail:
            print(i, t, x, l, d)
        if d == "1":
            t, x = turn((t, x))
            continue
        if t == "D":
            l += not x.strip("0")
            x = q(x)
            continue
        t, x, k = eat(x)
        l += k
        if t == "H":
            return "H", x, l, y[i + 1 :]
        t, x = turn((t, x))
    return t, x, l
