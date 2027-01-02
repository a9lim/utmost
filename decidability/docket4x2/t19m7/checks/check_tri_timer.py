"""Two finite T19 evaluations on a word simulate bounded M7 restarts."""

from collections import Counter
from itertools import product

from check_common import LONG
from check_sister import jopen, simulate
from doubled7 import B, mask


def header(j):
    if j < 2:
        return "11" * j
    if j % 2:
        return "1" * (j - 2) + "0111"
    return "1" * (j - 1) + "001"


def observe(w, j):
    y = jopen(header(j) + w)
    if y is None:
        return ""
    if j >= 2:
        assert y.startswith("1")
        return y[1:]
    return "1" + y if j == 0 else y


def test(w, j):
    a = observe(w, j)
    b = observe(w, j + 1)
    if a.startswith("0") or b.startswith("0"):
        return "halt", None
    if not a:
        assert not b
        return "sweep", None
    assert a.startswith("11")
    return "more", a[2:]


def check(w, budget, table=False):
    v = w
    n = 2 * mask(w)
    tag = "more"
    counts = Counter()
    if table:
        mode, _, visits = simulate(w)
    for j in range(budget + 1):
        if tag == "more":
            if table:
                assert visits[j][1] == v
            if j >= 2:
                p = jopen(v)
                assert jopen(header(j) + w) == ("11" + p if p else None)
            n = B(n)
            y = jopen(v)
            assert n == mask(y or "") and bool(n) == bool(y)
            if not n:
                tag, v = "sweep", None
            elif n % 2:
                tag, v = "halt", None
            else:
                v = y[1:]
        actual = test(w, j)
        assert actual == (tag, v), (w, j, actual, (tag, v))
        counts[tag] += 1
        if tag == "more":
            assert len(v) == len(w) + j + 1 and 2 * mask(v) == n
    if table:
        assert tag == mode
    return counts


def report():
    counts = Counter()
    for k in range(16):
        for x in product("01", repeat=k):
            counts.update(check("".join(x), 12, table=(k <= 11)))
    print("65535 words, 13 budgets each, raw table through length 11")
    print(sum(counts.values()), dict(counts))
    counts = check(LONG, 60, table=True)
    print("Raw 19-restart example", dict(counts))
    for j in (17, 18, 19, 20, 21):
        a, b = [jopen(header(i) + LONG) for i in [j, j + 1]]
        print(j, header(j), (a or "-")[:18], (b or "-")[:18], test(LONG, j)[0])
    for i in range(8):
        g = "1000010001" + "0" * (2 * i + 1) + "10"
        for t in ["", "101110", "0000"]:
            for j in [2, 3, 7, 10, 20, 50, 100]:
                p = jopen(header(j) + g + t)
                assert p == "111" + g + "1" * (j + 1) + t
    print("Compared 168 drifting outputs including index 100")


if __name__ == "__main__":
    report()
