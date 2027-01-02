"""Audit both 48-bit searches and repeat their finite tests on small inputs.

Run from this directory. The witness for maximum depth can differ because
the traversals have different orders. Check both by solving for the path
backwards, then verifying forwards with the ordinary A and B definitions.
"""

from collections import Counter
from functools import cache
from pathlib import Path
import sys

from doubled import A, od
from doubled7 import B, root


@cache
def inverse(y):
    """All positive x with A(x)=y. The inverse recursion is well founded."""
    if y < 5:
        return set()
    if y % 2:
        return {y // 2} if y % 4 == 1 and not od(y // 4) else set()
    s = inverse(y // 2)
    return {2 * x - 1 for x in s} | {4 * x for z in s for x in inverse(z) if not od(x)}


@cache
def path(s):
    if s == 1:
        return ""
    if not s % 2:
        t = path(s // 2)
        if t is not None:
            return t + "U"
        for v in sorted(inverse(s // 2)):
            t = path(v)
            if t is not None:
                return t + "V"


def run(script):
    n = 1
    for ch in script:
        n = 2 * n if ch == "U" else 2 * A(n)
    return n


def ray(n, bits):
    for j in range((bits - 12) // 2):
        if n % (1 << (14 + 2 * j)) == root(j):
            return j


def test(s, bits, high):
    limit = 1 << bits
    n = (2 if high else 1) * limit - s
    for i in range(500):
        if n % 4 or n == 0 or od(n):
            return i, None
        j = ray(n, bits)
        if j is not None:
            assert B(n) == 2 * n - root(j)
            return i, j
        b = B(n)
        if high:
            if 2 * n - b >= limit:
                return i + 1, None
            n = b
        else:
            n = b % limit
    raise AssertionError((s, bits, high))


def rows(file):
    mode = None
    for line in Path(file).read_text().splitlines():
        p = line.split()
        if not p[0].isdigit():
            mode = p[0]
            continue
        if mode == "bits":
            yield (mode, int(p[0])), int(p[1])
            continue
        k, count, steps, depth, witness, rays = map(int, p[:6])
        by = dict(tuple(map(int, a.split("/"))) for a in p[6:])
        assert rays == sum(by.values()) and all(0 <= j and 14 + 2 * j <= k for j in by)
        if depth:
            assert 0 < witness < 1 << k
            assert run(path(witness)) == witness
            assert test(witness, k, mode == "gap")[0] == depth
        else:
            assert witness == 0
        yield (mode, k), (count, steps, depth, by)


def from_scratch(k, high, seeds):
    steps = count = depth = 0
    by = Counter()
    for s, weight in seeds.items():
        if s >= 1 << k:
            continue
        t, j = test(s, k, high)
        count += weight
        steps += weight * t
        depth = max(depth, t)
        if j is not None:
            by[j] += weight
    return count, steps, depth, dict(by)


def seed_counts(m):
    """Check multiplicities by all trit histories and trailing doublings."""
    from tricontrol import chain
    from doubled import code

    result = Counter(1 << i for i in range(m))

    def visit(x):
        c = chain(x)
        if c is None:
            return
        y = 2 * code(c[1])
        if y >= 1 << m:
            return
        while y < 1 << m:
            result[y] += 1
            y *= 2
        for t in "012":
            visit(x + t)

    visit("")
    return result


def direct(k):
    """All inputs of k bits. Follow clipped B until a terminal point or cycle."""
    top = 1 << k
    live = {0: False}
    loops = []
    for n in range(1, top):
        v = n
        seen = {}
        while not v % 2 and v not in live and v not in seen:
            seen[v] = len(seen)
            v = B(v) % top
        if v in seen:
            loop = tuple(list(seen)[seen[v] :])
            loops.append(loop)
            live[v] = True
        for a in seen:
            live[a] = live.get(v, False)
    assert sorted(loops) == [(root(j),) for j in range((k - 12) // 2)]
    return sum(live.values()), len(loops)


def check(k=48, small=20):
    a = dict(rows(f"gapseeds{k}.log"))
    b = dict(rows(f"gapdirect{k}.log"))
    assert a == b
    for i in range(1, k + 1):
        assert a["clip", i][0] == sum(a["bits", j] for j in range(1, i + 1))
    print("All counters and maximum-depth witnesses verified through", k)
    for mode in ("clip", "gap"):
        c, steps, depth, hits = a[mode, k]
        print(mode, c, "paths,", steps, "steps, depth", depth, "ray hits", sum(hits.values()))
    s = seed_counts(small)
    reverse = {n for n in range(1, 1 << min(16, small)) if path(n) is not None}
    assert reverse == {n for n in s if n < 1 << min(16, small)}
    for i in range(1, small + 1):
        assert from_scratch(i, False, s) == a["clip", i]
    print(
        "Inverse through",
        min(16, small),
        "bits. Trit enumeration and clipped tests agree through",
        small,
        "bits,",
        len(s),
        "distinct seeds,",
        sum(s.values()),
        "paths",
    )
    print("Direct clipped orbits at", small, "bits (live starts, cycles)", direct(small))
    if small == k:
        assert from_scratch(k, True, s) == a["gap", k]
        print("Direct gap test agrees at", k, "bits")


if __name__ == "__main__":
    check(*map(int, sys.argv[1:]))
