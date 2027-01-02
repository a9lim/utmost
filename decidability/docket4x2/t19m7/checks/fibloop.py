"""Accelerated H recurrence with local loop detection."""

from collections import Counter
import itertools
from fibtiles import bitstring, Halt, Fuel, physical, left_A


class Cycle(Exception):
    pass


def calc(w, cap=20000, record=False):
    memo = {}
    active = []
    stack = set()
    calls = []

    def H(w):
        if w in memo:
            return memo[w]
        if w in stack:
            raise Cycle(active[active.index(w) :])
        if len(active) > 500 or len(calls) > cap:
            raise Fuel
        active.append(w)
        stack.add(w)
        calls.append(w if record else None)
        v = step(w)
        memo[w] = v
        stack.remove(w)
        active.pop()
        return v

    def step(w):
        n = w.find("R")
        if n < 0:
            raise Halt
        t = w[n:]
        j = len(t) - len(t.lstrip("R"))
        x = "P" * ((j + 1) // 2) + ("R" + t[j + 1 :] if j < len(t) else "")
        if j % 2 == 0:
            return "C", "R" * (2 * n) + x
        for i in range(2 * n):
            q, y = H(x)
            if q == "D":
                return "C", "R" * (2 * n - i - 1) + y
            x = "P" + y
        return "D", x

    try:
        return H(w), calls
    except Halt:
        return None, calls
    except Fuel:
        return "fuel", calls
    except Cycle as c:
        return c.args[0], calls


def show(n=16):
    C = Counter()
    e = {}
    for i in range(n + 1):
        for v in itertools.product("PR", repeat=i):
            w = "".join(v)
            y, _ = calc(w)
            if isinstance(y, list):
                k = tuple(sorted(y))
                C[k] += 1
                e.setdefault(k, w)
            elif y == "fuel":
                print("excess", w)
    print(n, len(C))
    for k, i in C.most_common(24):
        print(i, e[k], k)


if __name__ == "__main__":
    show()
