"""Cross-check the rational arithmetic and the six-cycle with A and B."""

from functools import lru_cache
from math import gcd
from random import Random

from doubled import A
from doubled7 import B, root


@lru_cache(maxsize=60000)
def R(b, n):
    if n <= 0:
        return 0
    if n & 1:
        return 2 * R(b, (n - b) // 2)
    if (n & -n).bit_length() % 2 == 0:
        return max(0, 2 * n - b)
    return 2 * R(b, R(b, n // 4))


def power(f, q, n):
    for _ in range(q):
        n = f(n)
    return n


phases = [144133, 287636, 198280, 396497, 790096, 72098]


def check():
    rng = Random(19707)
    for i in range(12000):
        a, b = 2 * rng.randrange(400) + 1, 2 * rng.randrange(400) + 1
        D = 2 ** rng.randrange(1, 23)
        n = rng.randrange(D)
        x = b * n - D * rng.randrange(b * n // D + 1)
        assert R(a * b, a * x) == a * R(b, x)
        assert R(b, b * n) == b * B(n)
        y, m, d = x, n, b * n - x
        for j in range(13):
            assert y == max(0, b * m - d)
            y, m, d = R(b, y), B(m), 2 * d
        h = rng.randrange(1, 40)
        c = b * n + D * h
        z, r = c, n
        for j in range(13):
            assert b * r == max(0, z - (D * h << j))
            z, r = R(b, z), B(r)
    print("12000 random odd-denominator comparisons, 13 steps both ways")

    for q, x in [(6, x) for x in phases] + [(1, root(j)) for j in range(10)]:
        b = 2**q - 1
        assert gcd(x, b) == 1
        if b == 63:
            assert R(b, x) == phases[(phases.index(x) + 1) % 6]
        else:
            assert R(1, x) == x
        for k in range(1, x.bit_length() + 1):
            D = 2**k
            n = x * pow(b, -1, D) % D
            if b * n >= x:
                break
        assert 0 < n < D and (b * n - x) % D == 0
        z = (b * n - x) // D
        m = D - n
        assert power(B, q, n) == n + D * z
        y = power(A, q, m)
        assert y == m + D * (b - z)
        assert y - (m << q) == x
        assert (y - m) // ((y - m) & (m - y)) < 2**q
        for h in [0, 1, 7, 13, 137]:
            t = n + D * h
            f = x
            for i in range(4 * q):
                assert (2 * t - B(t)) * b == 2 * f - R(b, f)
                assert t % 2 == f % 2
                t, f = B(t), R(b, f)
        print("q x k n z m t", q, x, k, n, z, m, b - z)

    count = 0
    found = set()
    for m in range(1, 32769):
        y = m
        for q in range(1, 13):
            y = A(y)
            if y is None:
                break
            if y >= 2 ** (q + 16):
                break
            d = y - m
            D = d & -d
            t = d // D
            if t >= 2**q:
                continue
            x = y - (m << q)
            b = 2**q - 1
            g = gcd(b, x)
            n = D - m
            assert 0 < n < D and power(B, q, n) == n + D * (b - t)
            assert power(lambda v: R(b, v), q, x) == x
            found.add((x // g, b // g))
            count += 1
    print(count, "short increments, distinct reduced phase values", sorted(found))
    assert found == {(root(0), 1), (root(1), 1)} | {(x, 63) for x in phases}


if __name__ == "__main__":
    check()
