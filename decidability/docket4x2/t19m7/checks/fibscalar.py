"""One scalar recursive function for M7. n is the value of the left word."""

from math import isqrt
from collections import Counter
import sys


def z(n):
    assert n >= 0
    return (n + isqrt(5 * n * n)) // 2 + 1


def rec(n):
    return n >= 2 and z(n + 1) - z(n - 1) == 4


class Cycle(Exception):
    pass


class Halt(Exception):
    pass


class Limit(Exception):
    pass


def scalar(n, budget=20000, trace=False):
    stack = []
    seen = set()
    memo = {}

    def f(n):
        nonlocal budget
        if n in memo:
            return memo[n]
        if n in seen:
            raise Cycle(stack[stack.index(n) :])
        if n == 1:
            raise Halt
        budget -= 1
        if budget < 0 or len(stack) > 700:
            raise Limit
        if trace:
            print(" " * len(stack), n, end="")
        if not rec(n):
            if trace:
                print(" ->", n + 1)
            return n + 1
        m = 2 * n - z(n)
        assert z(z(m)) == n
        if trace:
            print(" reduce to", m)
        stack.append(n)
        seen.add(n)
        y = z(f(z(f(f(m)))))
        assert y >= n + 1
        seen.remove(n)
        stack.pop()
        memo[n] = y
        if trace:
            print(" " * len(stack), n, "->", y)
        return y

    try:
        return f(n)
    except Cycle as g:
        return g.args[0]
    except Halt:
        return None
    except Limit:
        return "limit"


def program(w):
    n = 1
    for b in w:
        if b == "1":
            n = scalar(n)
            if n is None:
                return "halt"
            if isinstance(n, list):
                return "drift"
            if n == "limit":
                return "limit"
        n = z(n)
    return "sweep"


def check(m=24000):
    from check_fib import value, excursion
    from fibloop import calc, physical
    from check_tiles import key, play
    from fibtiles import bitstring

    w = ""
    counts = Counter()
    for n in range(1, m + 1):
        _, _, _, w = excursion(w, q=2)
        assert value(w) == n
        q = scalar(n)
        if w[0] == "0":
            assert q == n + 1
        else:
            assert rec(n) == w.startswith("101")
            p = w[1:].replace("01", "P").replace("1", "R")
            assert bitstring(p) == w[1:]
            r, _ = calc(p)
            if isinstance(r, list):
                assert [value("1" + bitstring(s)) for s in r] == q
            elif r is None:
                assert q is None
            else:
                assert value(physical(r)) == q, (n, w, q, p, r, value(physical(r)))
        counts[
            "loop"
            if isinstance(q, list)
            else "halt"
            if q is None
            else "simple"
            if q == n + 1
            else "return"
        ] += 1
    print(m, dict(counts))
    for k in range(20):
        n = value("1" + bitstring(key(k)))
        assert scalar(n) == [n]
    for v in range(1, 1 << 15):
        w = bin(v)[3:]
        assert program(w) == play(w), w
    print(20, "loops and", 2**15 - 1, "scripts checked")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        print(scalar(int(sys.argv[1]), trace=True))
    else:
        check()
