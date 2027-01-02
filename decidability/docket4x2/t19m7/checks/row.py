"""One J pass reads, then rewrites, an arbitrary sequence of three records."""

from history import rawact, residual, inst, triggers
from itertools import product

S = "111100001000100010"
U = "1001000100011100"
G = ["1110000101001000100010", "1000010111001000100010", "10000101001000100010"]
P = ["T00T00T0TT0T0T0", "T00T00T0T000TT00", "T00T00T0TT0T00"]


def code(z):
    return "".join(G[i] for i in z)


def check():
    assert rawact("T", U) == S
    for g, p in zip(G, P):
        r = residual("T", g)
        assert "0" not in r and inst(r) == "T" + p
        assert rawact(p, S) == S + g
    for k in range(6):
        for v in product(range(3), repeat=k):
            g = code(v)
            assert rawact("T", g + U) == S + g
    print("checked 364 rows")


def factor(u, arr=P):
    for i, p in enumerate(arr):
        if p.startswith(u):
            return [i], p[len(u) :]
        if u.startswith(p):
            x = factor(u[len(p) :], arr)
            if x:
                return [i] + x[0], x[1]


def nextpass(s=S):
    first = 0
    for p, n, r in triggers(s, 22, 400000):
        if n != 0:
            continue
        v = factor(r)
        if v:
            print("match", s, p, r, v)
            return
        i = 0
        while factor(r[: i + 1]):
            i += 1
        if i > first:
            print("near", s, p, i, r, factor(r[:i]))
            first = i


if __name__ == "__main__":
    check()
    nextpass()
