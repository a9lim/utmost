"""T19 in right differences. The omitted left boundary bit is the parity."""

from functools import lru_cache
from itertools import product
from pattern_obstruction import H


def d(w):
    return "".join("1" if a != b else "0" for a, b in zip(w, w[1:] + "0"))


def tau(z):
    if not z:
        return "1"
    return ("1" if z[0] == "0" else "0") + z[1:]


@lru_cache(120000)
def G(z):
    if z.count("1") % 2 == 0:
        return "0" + tau(z)
    if z == "001011" or (z[0] == "1" and "1" not in z[1:]):
        return None
    k = 0 if z[0] == "0" else z.index("1", 1)
    y = z[k + 1 :]
    j = y.index("1")
    if not j % 2:
        return "0" * k + "1" + "0" * (j + 1) + "1" + tau(y[j + 1 :])
    a = G(y[1:])
    if a is None:
        return
    b = G(a)
    if b is not None:
        return "0" * (k + 1) + b


def verify(n):
    cnt = 0
    for i in range(n + 1):
        for j, t in enumerate(product("01", repeat=i)):
            if j % 16384 == 0:
                H.cache_clear()
            w = "".join(t)
            x = H(w)
            z = d(w)
            a = G(z)
            assert (None if x is None else d(x[1:])) == a, (w, x, z, a)
            if a is not None:
                assert d(x) == "0" + a
            assert und(z) == w and reduced(z) == a and from_T(z) == a, (w, z, a, reduced(z))
            cnt += 1
    print("verified", cnt, "words of length at most", n)


@lru_cache(120000)
def reduced(z):
    """Factor the prefix through a strictly smaller call on 0x."""
    if z.count("1") % 2 == 0:
        return "0" + tau(z)
    if z == "001011":
        return None
    if z[0] == "1":
        if "1" not in z[1:]:
            return None
        k = z.index("1", 1)
        u = reduced("0" + z[k + 1 :])
        return None if u is None else "0" * k + u
    i = z.index("1")
    if i % 2:
        return "1" + z[:i] + "1" + tau(z[i + 1 :])
    a = reduced(z[2:])
    if a is None:
        return None
    b = reduced(a)
    return None if b is None else "0" + b


def und(z):
    bits = []
    b = 0
    for v in reversed(z):
        b ^= int(v)
        bits.append(str(b))
    return "".join(reversed(bits))


@lru_cache(120000)
def T(z):
    """T(z) = G(0z) on words of odd weight."""
    assert z.count("1") % 2
    i = z.index("1")
    if i % 2 == 0:
        return "1" + "0" * (i + 1) + "1" + tau(z[i + 1 :])
    if z == "01011" or "1" not in z[i + 1 :]:
        return None
    j = z.index("1", i + 1)
    a = T(z[j + 1 :])
    if a is None:
        return None
    a = "0" * (j - i - 1) + a
    for _ in range((i + 1) // 2):
        a = T(a)
        if a is None:
            return None
    return "0" + a


def from_T(z):
    if z.count("1") % 2 == 0:
        return "0" + tau(z)
    if z[0] == "0":
        return T(z[1:])
    if "1" not in z[1:]:
        return None
    k = z.index("1", 1)
    a = T(z[k + 1 :])
    return None if a is None else "0" * k + a


if __name__ == "__main__":
    verify(18)
