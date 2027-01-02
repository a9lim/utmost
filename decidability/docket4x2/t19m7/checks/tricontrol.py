"""Generate T19 blank histories online from the far end of the trit word."""

from tripending import *
from check_joint import TEN
from iterate import J
from check_sister import jopen
from collections import Counter
import sys
import itertools


def do(y, d, op=J):
    if d == "0":
        if y[0] == "0":
            return "00" + y
        a = op(y[1:])
        return a and "1" + a
    return op(("1" if d == "2" else "") + y)


def chain(w, op=J):
    y = "001"
    g = 1
    for i, d in enumerate(w):
        p = y
        y = do(y, d, op)
        if not y:
            return
        g += len(y) - len(p) - 2 - (d == "2")
    return g, y


def encode(s, k):
    return "1" * k + "00" + "".join({"0": "00", "1": "10", "t": "1"}[a] for a in s[::-1]) + "1"


def verify(w):
    result = chain(w)
    a, t, s, k, g = normalize(w)
    if t == "H":
        assert result == (a, encode(s, k)), (w, a, s, k, result, encode(s, k))
    else:
        assert not result, (w, t, result)
    return bool(result)


def test(m=10):
    c = Counter()
    u = set()
    for i in range(m + 1):
        for p in itertools.product("012", repeat=i):
            w = "".join(p)
            c[verify(w)] += 1
            r = chain(w)
            if r:
                u.add(r[1])
    print(c, len(u))


def show(w):
    y = "001"
    g = 1
    for i, d in enumerate(w):
        p = y
        y = do(y, d)
        if not y:
            print(i + 1, d, "reject")
            return
        j = len(y) - len(p) - 2 - (d == "2")
        g += j
        if j:
            print(i + 1, d, j, g, y)
    print(g, len(y), y)


if __name__ == "__main__":
    test()
    show(TEN)
