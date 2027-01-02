"""Both evaluators on the common family. See T19Common.md."""

from itertools import product
from collections import Counter
import re
from check_sister import simulate, predict, jopen, flip, inner
from iterate import J, H

SHORT = {(0, 0), (1, 0), (1, 1)}
LONG = "100111011101010100100000001000100000000101010101111011001000000000100100"


def seed(a, i, x):
    return "1" * (2 * a + 1) + "00001" + "0" * (2 * i + 1) + "10110" + x


def index(w):
    m = re.match(r"(1(?:11)*)00001(0(?:00)*)10110", w)
    return tuple(len(s) // 2 for s in m.groups()) if m else None


def calls(a, i, x, n, extra):
    """Compare H, J, P, and the original inner operation of M7."""
    v = w = seed(a, i, x)
    if extra:
        assert (a, i) in SHORT
        n += 1
    for j in range(n):
        h = H("11" + w)
        w = J(w)
        assert h == (None if w is None else "11" + w)
        if v is not None:
            r = inner("0" + flip(v))
            v = jopen(v)
            assert r == (None if v is None else "0" + flip(v))
            assert v is None or v == w
        if w is None:
            break
        if extra and j == 0:
            w = "1" + w
            if v is not None:
                v = "1" + v
    return w, v


def check(nbits=6):
    seen = set()
    counts = Counter()
    for a, i, n, extra in product(range(4), range(4), range(5), (False, True)):
        if extra and (a, i) not in SHORT:
            continue
        for k in range(nbits + 1):
            for t in product("01", repeat=k):
                x = "".join(t)
                assert index(seed(a, i, x)) == (a, i)
                w, v = calls(a, i, x, n, extra)
                counts["stop" if w is None else "blanks" if v is None else "explicit"] += 1
                if v is not None and v not in seen:
                    seen.add(v)
                    outcome, _, visits = simulate(v)
                    prediction, log = predict(v)
                    assert prediction == outcome != "limit"
                    assert [u for _, u in visits] == log
    print(sum(counts.values()), "tests", dict(counts), len(seen), "distinct M7 starts")


def example():
    outcome, steps, visits = simulate(LONG)
    assert (outcome, steps, len(visits) - 1) == ("halt", 17332, 19)
    assert predict(LONG) == (outcome, [v for _, v in visits])
    print("M7 in A on 1[1]" + flip(LONG))
    for j, (n, v) in enumerate(visits):
        print(f"{j:2}  {n:5}  {str(index(v) or '-'):6}  {v}")
    assert index(visits[3][1]) == (0, 1)
    outcome2, steps2, visits2 = simulate(visits[3][1])
    assert (outcome2, steps2, len(visits2) - 1) == ("halt", 17045, 16)
    print("Halted after", steps, "steps, or", steps2, "from the first seed.")


if __name__ == "__main__":
    check()
    example()
