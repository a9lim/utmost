"""Look for trit blocks transmitted intact or changed by a pending evaluation."""

from tripending import *
from functools import lru_cache
from collections import Counter, defaultdict
from itertools import product


def sw(s):
    return 2 * len(s) - s.count("t")


def tw(w):
    return 2 * len(w) + w.count("2")


def weights(s):
    return sw(s) + 1


def twd(tag, w):
    return tw(w) + (tag == "N")


@lru_cache(None)
def strings(n, typ="trit"):
    if n == 0:
        return [""]
    return [
        a + w
        for a, d in zip(
            "01t" if typ == "stack" else "012", (2, 2, 1) if typ == "stack" else (2, 2, 3)
        )
        if n >= d
        for w in strings(n - d, typ)
    ]


def words(M, typ="trit", lo=0):
    for n in range(lo, M + 1):
        yield from strings(n, typ)


def feed(s, k, x):
    for i in range(k):
        x, l = q(x), int(not x.strip("0")) if i == 0 else l + int(not x.strip("0"))
    return eat(x, s, k=(l if k else 0))


def blocks(B, K=6, M=9):
    # S z = U S. Start with the least suffix S required to ask for fresh input.
    for k in range(K + 1):
        stack = [("", *feed("", k, B))]
        while stack:
            S, t, v, l = stack.pop()
            if t == "H":
                if l != k:
                    continue
                if len(v) < len(S):
                    continue
                if not v.endswith(S):
                    continue
                U = v[: len(v) - len(S)]
                assert sw(U) == tw(B)
                yield S, k, U
                continue
            for d in "01t":
                if sw(d + S) > M or l > k:
                    continue
                stack.append((d + S, *eat(v, d, t, l)))


def rot(b, k):
    return b[k:] + b[:k]


@lru_cache(None)
def outs(U, M=10):
    res = []
    for p in words(M):
        for r in "DN":
            t, v, k = eat(p, U, r)
            if t == r and not k and v.startswith(p):
                B = v[len(p) :]
                assert tw(B) == sw(U)
                res.append((r, p, B))
    return res


def scan(R=12, K=6, M=8, W=10):
    pairs = defaultdict(set)
    n = defaultdict(set)
    for B in words(R, lo=1):
        for S, k, U in blocks(B, K, M):
            for j in range(len(U)):
                V = rot(U, j)
                for r, p, y in outs(V, W):
                    # U=ab, V=ba, extra b prepended before S
                    pref = U[j:] if j else ""
                    e = (pref + S, k, V, r, p)
                    pairs[B, y].add(e)
                    if B == y:
                        n[B].add(e)
    print("pairs", len(pairs), "self", len(n))
    if n:
        for B, v in sorted(n.items(), key=lambda z: (tw(z[0]), z[0]))[:20]:
            print("self", B, len(v), sorted(v, key=lambda e: (sw(e[0]) + e[1] + tw(e[4]), e))[:3])
    return pairs


if __name__ == "__main__":
    import sys

    p = scan(*map(int, sys.argv[1:]))
    for b, y in p:
        if b != y and (y, b) in p:
            print(b + "↔" + y, len(p[b, y]), len(p[y, b]))
