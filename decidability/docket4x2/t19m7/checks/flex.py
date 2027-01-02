"""Family of two-parameter records."""

from row import *
import re


def g(i, j):
    return "1" * (1 + 2 * i) + "0000101" + "11" * j + "001000100010"


def p(i, j):
    a = residual("T", g(i, j))
    assert a.endswith("J") and "0" not in a
    return inst(a)[1:]


def parse(w):
    out = []
    while w:
        m = re.match("(1(?:11)*)000010(1(?:11)*)001000100010", w)
        if not m:
            return
        out.append((len(m.group(1)) // 2, len(m.group(2)) // 2))
        w = w[m.end() :]
    return out


def identify(w):
    y = rawact("T", w)
    if y and y.startswith(S):
        return parse(y[len(S) :])


def shifted(w):
    for k in range(len(w)):
        u = w[k:] + w[:k]
        x = identify(u)
        if x is not None:
            yield k, x


if __name__ == "__main__":
    for i, j in product(range(20), repeat=2):
        v = g(i, j)
        assert parse(v) == [(i, j)]
        assert rawact(p(i, j), S) == S + v
        for k, r in shifted(v):
            print(i, j, k, r)
