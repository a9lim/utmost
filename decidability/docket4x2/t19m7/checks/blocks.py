"""Block calculus for the two-rule recurrence on differences."""

from difference import T, tau
from itertools import product
from random import choice, choices, randint, seed
from collections import Counter
import re


def A(r, s):
    return "0" * (2 * r + 1) + "1" + "0" * s + "1"


def B(i):
    return "0" * (2 * i) + "11"


def bs(v):
    return "".join(map(B, v))


def L(r, x):
    for _ in range(r):
        if x is None:
            return
        x = T(x)
    return "0" + x if x is not None else None


def parse(x):
    k = x.index("1")
    assert x[k : k + 2] == "10", x
    t = x[k + 2 :]
    data = []
    while m := re.match("(?:00)*11", t):
        data.append(m.end() // 2 - 1)
        t = t[m.end() :]
    return k, tuple(data), t


def start(r, j, v):
    return "010" + B(0) * r + B(1) + B(j) + "1" + tau(bs(v))


def probe(n):
    c = Counter()
    e = {}
    seed(6944)
    for _ in range(n):
        args = (randint(0, 3), randint(0, 3), choices([0, 0, 0, 1, 1, 2], k=randint(0, 9)))
        x = start(*args)
        p = []
        for i in range(55):
            k, d, t = parse(x)
            key = min(5, len(d)), k % 2, t[:2] if len(d) < 3 else "-"
            c[key] += 1
            e.setdefault(key, (args, list(reversed(p)), (k, d, t)))
            v = choice([0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 4, 5])
            p.append(v)
            x = L(v, x)
            if x is None:
                break
    print(c)
    for k in sorted(e):
        if k[0] < 3:
            print(k, e[k])


if __name__ == "__main__":
    probe(4000)
