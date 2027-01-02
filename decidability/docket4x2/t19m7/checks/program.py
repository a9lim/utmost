"""Finite checks for the program identity and the regular test language."""

from itertools import product
from functools import lru_cache
import re
from difference import d, T
from iterate import J
from jstack import words

language = re.compile(r"1(?:0*11)*0011(?:0(?:00)*1)+")


def enc(p):
    return "".join("11" if i == "J" else "0" for i in p)


def e(x):
    return None if x is None else d("1" + x)


def pre(u, x):
    return None if x is None else u + x


def execute(f, b, p, x):
    y = f(x)
    for i in reversed("J" + p):
        if y is None:
            return
        y = f(y) if i == "J" else b + y
    return pre(b, y)


def verify(p, x):
    v = enc(p)
    t = "1" + v + "01" + x
    y = J(t)
    assert y == execute(J, "1", p, x), (p, x)
    z = e(x)
    assert e(t) == d("11" + v) + "1" + z
    assert e(y) == T(e(t)) == execute(T, "0", p, z), (p, x)


@lru_cache(maxsize=None)
def odds(n):
    if n == 0:
        return [""]
    return ["0" * i + "1" + w for i in range(1, n, 2) for w in odds(n - 1 - i)]


@lru_cache(maxsize=None)
def blocks(n):
    if n == 0:
        return [""]
    return ["0" * i + "11" + w for i in range(n - 1) for w in blocks(n - 2 - i)]


def tests(n):
    for j in range(2, n - 4, 2):
        for s in blocks(n - 5 - j):
            for t in odds(j):
                yield "1" + s + "0011" + t


def exact_counts(n):
    # z^7 (1-z) / ((1-z-z^2) (1-2 z^2))
    ans = []
    for i in range(n + 1):
        a, b, c, d = ([0] * 4 + ans)[-4:]
        ans.append(d + 3 * c - 2 * b - 2 * a + (i == 7) - (i == 8))
    return ans


def check(n, limit=11):
    cnt = 0
    for i in range(n + 1):
        for p in words(i):
            for k in range(min(limit, n - i) + 1):
                for b in product("01", repeat=k):
                    verify(p, "".join(b))
                    cnt += 1
    print("verified J and T on", cnt, "program and data pairs through combined width", n)
    counts = exact_counts(n)
    for i in range(n + 1):
        val = list(tests(i))
        assert len(set(val)) == len(val) == counts[i]
        assert all(language.fullmatch(w) for w in val)
        if i <= 18:
            assert sorted(val) == [
                w for b in product("01", repeat=i) if language.fullmatch(w := "".join(b))
            ]
    print("regular test counts by length", counts)


if __name__ == "__main__":
    check(17)
