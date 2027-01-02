"""Small direct graph check, then compare the recursive and small-step searches."""

from check_lap import width, call
from check_down import cases, logs, h
from doubled7 import root, B
from collections import Counter
import sys


def block(j):
    return str(j % 2 + 1) + "0" * (j // 2)


def split(x):
    a = x.rstrip("0")
    if a:
        return a[:-1], 2 * (len(x) - len(a)) + int(a[-1]) - 1


def score(a):
    s, y = a
    return width(y) + (s == "N")


def projected(x, cap):
    # For a hit on the prefix both endpoints must miss the nominal score.
    # Otherwise the exact return, including the tail, is determined.
    r = split(x)
    if not r:
        return
    u, k = r
    assert u + block(k) == x
    p = h(u)
    short = h(x)
    long = call(x, cap)
    limit = width(x) + 1
    if not p:
        assert not short or score(short) < limit
        assert not long or score(long) > limit
    else:
        z = k + width(u) + 1 - score(p)
        assert z >= k
        assert short == long == (p[0], p[1] + block(z)) and score(short) == limit


def graph(n):
    tests = Counter()
    edges = {}
    for x in cases(n):
        projected(x, n + 1)
        if not x or x.startswith("2"):
            continue
        a = x[1:]
        t = call(a, n)
        edges[x] = [a]
        if not t:
            continue
        tag, z = t
        if tag == "N" and x[0] == "0":
            y = "1" + z
        elif tag == "D" and x[0] == "1":
            y = z
        else:
            continue
        if width(y) > n:
            continue
        edges[x].append(y)
        if not z.startswith("2") and width(y) >= width(x):
            tests[width(y)] += 1
    # Visit BOTH children even when the first is known to have a result.
    closed = set()
    active = set()
    done = set()

    def visit(x):
        if x in done:
            return
        assert x not in active
        active.add(x)
        for y in edges.get(x, ()):
            if y == x:
                closed.add(y)
            else:
                visit(y)
        active.remove(x)
        done.add(x)

    for x in edges:
        visit(x)
    return tests, closed, len(done)


def verify(bound=49, probe=24):
    a, ca = logs(f"lapall{bound}.log")
    b, cb = logs(f"lapallstep{bound}.log")
    assert set(a) == set(b) == set(range(2, bound + 1))
    wsets = []
    for cycle_list in (ca, cb):
        nodes = set()
        for w, i, v in cycle_list:
            x = v.split("/")[0]
            assert i == "1" and width(x) == int(w)
            assert v == x + ("/1" if cycle_list is ca else "")
            assert x not in nodes
            nodes.add(x)
        wsets.append(nodes)
    got, dup = wsets
    assert dup == got == {"1" + "0" * j + "10102" for j in range((bound - 13) // 2 + 1)}
    for x in got:
        s = root(len(x) - 6)
        assert B(s) == s and call(x[1:], width(x)) == ("D", x)
    p = min(probe, bound)
    tests, closed, count = graph(p)
    assert closed == {x for x in got if width(x) <= p}
    for i in a:
        assert a[i]["tests"] == b[i]["tests"]
        assert a[i]["cycles"] == b[i]["cycles"] == sum(width(x) == i for x in got)
        if i <= p:
            assert tests[i] == a[i]["tests"]
    print("Direct graph and suffix check through width", p)
    print("Direct graph vertices considered:", count)
    print("Full counts match through width", bound)
    print("Peak candidates:", sum(r["tests"] for r in a.values()))
    for t in (a, b):
        print(
            "Walk steps:",
            sum(r["steps"] for r in t.values()),
            "longest:",
            max(r["longest"] for r in t.values()),
        )
    print("All", len(got), "cycles are single calls of cost one.")


if __name__ == "__main__":
    verify(*map(int, sys.argv[1:]))
