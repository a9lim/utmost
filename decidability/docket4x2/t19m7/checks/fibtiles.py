"""Left excursions of M7, nearest cells first. R denotes 1 and P denotes 01."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from strip7 import excursion
from check_fib import value


def bitstring(s):
    return s.replace("P", "0R").replace("R", "1")


def physical(t):
    if t is None:
        return
    q, s = t
    return ("1" if q == "D" else "01") + bitstring(s)


class Halt(Exception):
    pass


class Fuel(Exception):
    pass


def left_A(s, fuel=1000, trace=False):
    rem = fuel

    def B(t):
        q, x = t
        if q == "C":
            return "C", "R" + x
        c, y = H(x)
        if c == "D":
            return "C", y
        return "D", "P" + y

    def H(w):
        nonlocal rem
        rem -= 1
        if rem < 0:
            raise Fuel
        if trace:
            print(w)
        if not w:
            raise Halt
        n = len(w) - len(w.lstrip("P"))
        u = w[n:]
        if not u:
            raise Halt
        j = len(u) - len(u.lstrip("R"))
        t = ("D" if j % 2 else "C", "P" * ((j + 1) // 2) + ("R" + u[j + 1 :] if u[j:] else ""))
        for _ in range(2 * n):
            t = B(t)
        return t

    try:
        return H(s), fuel - rem
    except Halt:
        return None, fuel - rem
    except Fuel:
        return "fuel", fuel


def verify(m=12):
    c = 0
    deep = []
    for n in range(m + 1):
        for v in product("RP", repeat=n):
            w = "".join(v)
            l = "1" + bitstring(w)
            y, k = left_A(w, 350)
            q, t, d, u = excursion(l, q=0, fuel=20000, limit=len(l) + 80)
            if y == "fuel":
                assert q in ("deep", "fuel"), (l, q, t)
                deep.append(w)
                continue
            if y is None:
                assert q == "halt"
            else:
                assert y[0].lower() == q and physical(y) == u.rstrip("0"), (w, y, q, u, d)
                assert value(u) > value(l)
            c += 1
    print(c, "matched", len(deep), "unfinished", deep[:8])


if __name__ == "__main__":
    verify()
