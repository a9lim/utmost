"""The power rule in ordinary bits. J(v) is H(11v) with two ones removed."""

from functools import lru_cache
from itertools import product
from pattern_obstruction import H, leading
from difference import T, d


def parts(v):
    i = leading(v)
    if i % 2 == 0 or v == "1001" or "1" not in v[i:]:
        return None
    j = v.index("1", i)
    return (i + 1) // 2, j - i - 1, v[j + 1 :]


@lru_cache(120000)
def J(v):
    i = leading(v)
    if i % 2 == 0:
        return "0" * (i + 2) + "1" + v[i + 1 :]
    u = parts(v)
    if u is None:
        return
    r, s, x = u
    a = J(x)
    if a is None:
        return
    a = "1" * s + a
    for _ in range(r):
        a = J(a)
        if a is None:
            return
    return "1" + a


def calls(v):
    k = parts(v)
    if k is None:
        return
    r, s, x = k
    if parts(x):
        yield v, x
    a = J(x)
    if a is None:
        return
    a = "1" * s + a
    for _ in range(r):
        if parts(a):
            yield v, a
        a = J(a)
        if a is None:
            return


def check(n):
    cnt = 0
    for i in range(n + 1):
        for j, t in enumerate(product("01", repeat=i)):
            if j % 16384 == 0:
                H.cache_clear()
            v = "".join(t)
            q = J(v)
            assert H("11" + v) == (None if q is None else "11" + q)
            assert T(d("1" + v)) == (None if q is None else d("1" + q))
            cnt += 1
    print("verified", cnt, "words of length at most", n)


if __name__ == "__main__":
    check(18)
