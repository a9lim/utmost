"""Reflected M7 recursion. Test the T19 orbit against two word evaluators."""

from collections import Counter
import sys
from negfib import z, f, nested, advance
from check_relay import NINE, inspect
from check_sister import jopen
from iterate import J


def G(n):
    return z(f(n))


def encode(k):
    """Produce a program from 4 to z(k), k >= 3."""
    assert k >= 3
    d = []
    while k > 3:
        t = z(k) - k + 1
        assert 3 <= t < k
        if z(t) == k:
            d.append("1")
        else:
            assert z(t) == k + 1 and f(k + 1) == k
            d.append("0")
        k = t
    return "".join(reversed(d))


def run(n, cap=100, trace=False):
    """Diagnose an orbit. Never treat an inconclusive run as a negative."""
    for k in range(cap):
        if not n:
            return "hit", k
        y = f(n)
        if trace:
            print(f"{k:3}   n = {n}   f(n) = {y}   G(n) = {z(y)}")
        if k and y > 0 and n - y in (1, 6):
            return "escape", k
        n = z(y)
    return "unknown", cap


def check(w, trace=False):
    n = advance(w)
    assert (not n) == (jopen(w) is not None)
    if trace:
        t = 4
        print("Start", t)
        for i in w:
            t = advance(i, t)
            print(i, "→", t)
        assert t == n
    verdict, k = run(n, trace=trace)
    assert verdict != "unknown"
    y = J(w)
    if trace:
        print(verdict, "J(w) =", y)
    if y is None:
        assert verdict == "escape"
        return None
    assert verdict == "hit"
    assert len(y) == len(w) + k + 2
    return k


def main():
    c = Counter(check(bin(i)[3:]) for i in range(1, 1 << 17))
    print(sum(c.values()), "inputs with gap counts", dict(c))
    for k in range(3, 100003):
        w = encode(k)
        assert advance(w) == z(k)
    print("100000 inverse encodings checked")
    assert advance("1001") == 17 and G(17) == 17
    assert G(3) == 3
    assert check(NINE, True) == inspect(NINE) == 9
    print("Both fixed points and the nine-blank example checked")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for x in sys.argv[1:]:
            assert set(x) <= {"0", "1"}
            check(x, True)
    else:
        main()
