"""Programs preserving arbitrary binary payload across two complete restarts."""

from trifb import *
from check_sister import simulate, predict
from itertools import product

a = "0022011200002"
b = "0102010012202"
c = "0101021012202"
T = "100101111110100000010100001011010010101"
E = word(feed(S, 1, a)[1][:-6])
F2 = word(feed(S, 1, b)[1][:-6])
end0 = A(W)
u0 = start("111120222010022")
u1 = back1(u0)
u2 = back1(u1)
end1 = A(end0 + W)


def enc(w, j):
    q, v = ((Q, T), (L, L + E), (L, L + F2))[j]
    return "".join(q + v if d == "0" else v + q for d in w)


def words0(y):
    return u0 + enc(y, 0) + W * 2, u1 + enc(y, 1) + end0 + W, u2 + enc(y, 2) + end1


def check(y, n=0):
    w, v, z = [p + W * n for p in words0(y)]
    assert (
        jopen(w) == "1" + v and jopen(v) == "1" + z and jopen(z if not n else z[: -22 * n]) is None
    )
    h, l = predict(w, 40)
    return h, len(l) - 1


def detail(y, p, extra=""):
    r, t = effect(p, ("N", ""))[:2]
    print(y, r, t[:38], last("N", "#", p + extra)[:3])


if __name__ == "__main__":
    print(u0, u1, u2, end0, end1)
    for j in range(3):
        for d in "01":
            print(j, d, enc(d, j), effect(enc(d, j), ("N", P)))
    for n in range(8):
        c0 = Counter()
        e = {}
        for i in range(1, 1 << 6):
            w = bin(i)[3:]
            if not n:
                continue
            h = check(w, n - 1)
            c0[h] += 1
            e.setdefault(h, w)
        print(n, c0, e, flush=True)
