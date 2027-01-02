"""Magnitudes of negative codes. A scan return is signalled by 0."""

from math import isqrt
from functools import lru_cache


def z(n):
    return (n + isqrt(5 * n * n)) // 2


def nested(n):
    return z(n + 1) - z(n - 1) == 4


@lru_cache(maxsize=100000)
def f(n):
    assert n >= 0, n
    if n <= 2:
        return 0
    if not nested(n):
        return n - 1
    m = 2 * n - z(n)
    assert 2 <= m < n and z(z(m)) == n
    a = f(m)
    b = f(a)
    k = z(b)
    assert k < n, (m, n, a, b, k)
    y = z(f(k))
    assert y < n, (m, n, a, b, k, y)
    return y


def advance(w, n=4):
    for i in w:
        if i == "0":
            n = f(n)
        if not n:
            return 0
        n = z(n)
    return n


def test(N=16):
    from check_sister import jopen
    from collections import Counter

    counts = Counter()
    for i in range(1, 2 ** (N + 1)):
        w = bin(i)[3:]
        n = advance(w)
        p = jopen(w)
        if bool(n) != (p is None):
            print(w, n, p)
            return
        counts[n == 0] += 1
    print(counts)


if __name__ == "__main__":
    test()
