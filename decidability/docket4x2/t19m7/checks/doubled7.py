"""One total arithmetic recursion for M7 and its reflection in T19."""

from collections import Counter
from functools import lru_cache

from doubled import A, code, od


@lru_cache(maxsize=60000)
def B(n):
    if n == 0:
        return 0
    if n % 2:
        return 2 * B(n // 2)
    if od(n):
        return 2 * n - 1
    x = B(n // 4)
    assert x < n
    return 2 * B(x)


flip = str.maketrans("01", "10")


def mask(w):
    return int("0" + w.translate(flip)[::-1], 2)


def bits(n):
    return bin(n)[2:][::-1].translate(flip).rstrip("1")


def root(j):
    return 3 * 2 ** (12 + 2 * j) - 1092


def orbit(n, limit=50):
    v = [n]
    for _ in range(limit):
        if not n:
            return "sweep", v
        if n % 2:
            return "halt", v
        n = B(n)
        assert 0 <= n < 2 * v[-1]
        v.append(n)
    return "limit", v


def check(width):
    from check_sister import jopen, predict

    counts = Counter()
    reflected = 0
    for i in range(1, 2 ** (width + 1)):
        w = bin(i)[3:]
        m = 2 * mask(w)
        n = 2 * code(w)
        p = 2 ** (len(w) + 1)
        assert n + m == p
        assert bits(m // 2) == w.rstrip("1")
        t = jopen(w)
        assert B(m) == (mask(t) if t else 0), (w, t, B(m))
        status, words = predict(w)
        h, path = orbit(m)
        assert h == ("limit" if status == "drift" else status), (w, status, h, path[:15])
        assert path[: len(words)] == [2 * mask(z) for z in words]
        counts[status] += 1
        for b in path[1:]:
            p *= 2
            n = A(n)
            assert b == (p - n if n and n < p else 0), (w, n, b, p)
            reflected += 1
    print(sum(counts.values()), "inputs through length", width, dict(counts))
    print(reflected, "reflected iterates checked, up to 50 per input")
    for j in range(40):
        u = "1000010001" + "0" * (2 * j + 1) + "10"
        d = 2 ** (14 + 2 * j)
        assert 2 * mask(u) == root(j)
        assert root(j) % 512 == 444
        for t in (0, 1, 7, 111, 2027):
            assert orbit(root(j) + d * t, 20)[1] == [root(j) + d * t * 2**k for k in range(21)]
        a = d - root(j)
        for k in range(1, 21):
            a = A(a)
            assert a == d * 2**k - root(j)
    print("40 drift roots, 5 suffixes and 20 steps each, plus reflected A trajectories")


if __name__ == "__main__":
    import sys

    check(int(sys.argv[1]) if len(sys.argv) > 1 else 16)
