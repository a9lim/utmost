"""Cross-check two full logs, including a small direct enumeration."""

from functools import lru_cache
from pathlib import Path
from collections import Counter
import sys

from doubled7 import B, mask, root
from tritwin import jump
from tri_engine import last


def width(x):
    return 2 * len(x) + x.count("2")


@lru_cache(maxsize=24000)
def call(x, cap):
    """Return data only if it fits. The primary rank is cap."""
    if not x or width(x) + 1 > cap:
        return
    a, u = x[0], x[1:]
    if a == "2":
        value = "D", "2" + jump(u)
    else:
        t = call(u, cap - 2)
        if not t:
            return
        tag, z = t
        if a == "0":
            if tag == "N":
                return call("1" + z, cap)
            value = "D", jump(jump(z))
        elif tag == "N":
            value = "D", "1" + jump(z)
        else:
            r = call(z, cap - 1)
            if not r:
                return
            value = ("N", r[1]) if r[0] == "D" else ("D", "0" + r[1])
    if width(value[1]) + (value[0] == "N") <= cap:
        return value


def step(x, cap):
    if not x or x[0] == "2":
        return
    t = call(x[1:], cap)
    if x[0] == "0":
        if not t or t[0] != "N":
            return
        t = call(t[1], cap)
    if t and t[0] == "D":
        return t[1]


def small(count):
    def generate(m, x=""):
        yield x
        for c in "012":
            if (n := m - width(c)) >= 0:
                yield from generate(n, x + c)

    tests = Counter()
    flat = Counter()
    solutions = set()
    for x in generate(count):
        w = width(x)
        y = step(x, w)
        if y and not y.startswith("2"):
            tests[w] += 1
            flat[w] += width(y) == w
            visited = {x}
            while y and y not in visited:
                visited.add(y)
                y = step(y, w)
            if y == x:
                assert len(visited) == 1
                solutions.add(x)
    return tests, flat, solutions


def read(name):
    rows = {}
    solutions = set()
    for line in Path(name).read_text().splitlines():
        p = line.split()
        if p[0] == "cycle":
            assert int(p[2]) == 1 and len(p) == 4
            x = p[3]
            assert x not in solutions and int(p[1]) == width(x)
            solutions.add(x)
        elif p[0] == "width":
            cols = [p.index(c) for c in ("tests", "equal", "cycles")]
        else:
            assert int(p[0]) not in rows
            rows[int(p[0])] = tuple(int(p[i]) for i in cols)
    return rows, solutions


def main(n=49, probe=24):
    rows, sol = read(f"lap{n}.log")
    assert (rows, sol) == read(f"lapstep{n}.log")
    assert sorted(rows) == list(range(2, n + 1))
    tests, flat, known = small(min(n, probe))
    for w in rows:
        if w <= probe:
            assert rows[w] == (tests[w], flat[w], sum(width(x) == w for x in known))
        assert rows[w][2] == sum(width(x) == w for x in sol)
    assert sol == {"1" + "0" * j + "10102" for j in range((n - 13) // 2 + 1)}
    for x in sorted(sol):
        j = len(x) - 6
        w = "1000010001" + "0" * (2 * j + 1) + "10"
        assert last("N", "", w[:-1], True)[1:] == ("N", x, "")
        assert len(w) == width(x) and step(x, width(x)) == x
        assert B(2 * mask(w)) == 2 * mask(w) == root(j)
    print("Direct recomputation through width", min(n, probe))
    print("Full counts match through width", n)
    print("Tests, equal width, cycles:", *(sum(i) for i in zip(*rows.values())))
    print("All are fixed points. Largest root", root(len(sol) - 1))


if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
