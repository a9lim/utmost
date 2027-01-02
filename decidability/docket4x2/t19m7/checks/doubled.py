"""Cross-check T19's arithmetic recursion and the test for A(n) = 4n."""

from functools import lru_cache


def od(n):
    assert n > 0
    return (n & -n).bit_length() % 2 == 0


@lru_cache(maxsize=60000)
def A(n):
    """Ordinary result, or None at a known stop. May diverge in principle."""
    if n in (1, 20):
        return None
    if n % 2:
        t = A((n + 1) // 2)
    elif od(n):
        return 2 * n + 1
    else:
        t = A(n // 4)
        if t:
            t = A(t)
    return 2 * t if t else None


def code(w):
    return int("0" + w[::-1], 2) + 1


def dec(n):
    assert n > 0
    return bin(n - 1)[2:][::-1].rstrip("0")


def table(end):
    t = [0] * (end + 1)
    for n in range(2, end + 1):
        if n % 2:
            a = 2 * t[(n + 1) // 2]
        elif od(n):
            a = 2 * n + 1
        else:
            m = t[n // 4]
            a = 2 * t[m] if 0 < m < n else 0
        if a <= 4 * n:
            t[n] = a
    return t


def check(width):
    from iterate import J
    from collections import Counter

    end = 2**width
    t = table(2 * end)
    c = Counter()
    for n in range(1, end + 1):
        w = dec(n).ljust(width, "0")
        assert code(w) == n
        y = J(w)
        a = A(2 * n)
        assert a == (code(y) if y else None), (n, w, a, y)
        c["return" if a else "stop"] += 1
    for n in range(1, 2 * end + 1):
        a = A(n)
        assert t[n] == (a if a and a <= 4 * n else 0)
    print(end, "padded words", dict(c))
    print(2 * end, "tab entries, equalities", [i for i in range(1, len(t)) if t[i] == 4 * i])
    from check_relay import NINE
    from check_joint import TEN
    from check_gold import encode
    from negwords import B, decode

    for w in (NINE, encode(B(decode(TEN)) + 1)):
        a = A(2 * code(w))
        assert dec(a) == J(w)
        print(len(w), "input bits, gap", len(dec(a)) - len(w) - 2)
    print("A(9) =", A(9), "and A(36) =", A(36))


if __name__ == "__main__":
    import sys

    check(int(sys.argv[1]) if len(sys.argv) > 1 else 17)
