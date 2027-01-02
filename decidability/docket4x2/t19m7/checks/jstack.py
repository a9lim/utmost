"""Small-step form of the two-rule calculator. The rightmost J runs first."""

from itertools import product
from functools import lru_cache


def step(w):
    i = w.rfind("J")
    if i < 0:
        return "return", w
    t = w[i + 1 :]
    p = w[:i]
    a = len(t) - len(t.lstrip("1"))
    if a % 2 == 0:
        return ("grow" if a == len(t) else "even"), p + "0" * (a + 2) + "1" + t[a + 1 :]
    if t == "1001" or "1" not in t[a:]:
        return "stop", w
    j = t.index("1", a)
    return "odd", p + "1" + "J" * ((a + 1) // 2) + "1" * (j - a - 1) + "J" + t[j + 1 :]


def count(w):
    return len(w) + w.count("J")


def trajectory(w, limit=2000):
    for i in range(limit):
        k, v = step(w)
        yield w, k
        if k in ["stop", "return"]:
            return
        assert v < w and count(v) == count(w) + (k == "grow"), (w, v, k)
        w = v
    raise RuntimeError(w)


@lru_cache(120000)
def nxt(w):
    # Find next growth on a word before evaluation touches its outer stack.
    assert not "0" in w
    for i, (v, k) in enumerate(trajectory(w)):
        if k == "grow" and i:
            j = 0
            while j < min(len(w), len(v)) and w[j] == v[j]:
                j += 1
            return w[:j], w[j:], v[j:], i
        if k in ("stop", "return"):
            return


def words(n):
    if n == 0:
        yield ""
    if n >= 1:
        for x in words(n - 1):
            yield x + "1"
    if n >= 2:
        for x in words(n - 2):
            yield x + "J"


def events(n):
    for j in range(0, n - 1, 2):
        for p in words(n - 2 - j):
            yield p + "J" + "1" * j


def check(n):
    from iterate import J

    c = 0
    for i in range(n + 1):
        for v in product("01", repeat=i):
            x = "".join(v)
            for w, k in trajectory("J" + x):
                pass
            y = None if k == "stop" else w
            assert J(x) == y
            c += 1
    print("verified", c)


if __name__ == "__main__":
    check(15)
