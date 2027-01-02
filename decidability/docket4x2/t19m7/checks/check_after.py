"""Odd arithmetic terms in B and A. Continue after a physical M7 halt."""

from collections import Counter

from doubled import A
from doubled7 import B, root, mask
from check_common import LONG


def ready(n):
    v = bin(n)[2:][::-1].split("0")
    v += [""] * 4
    a, b, i, j = map(len, v[:4])
    assert a >= 2 and a % 2 == 0 and b % 2 and i % 2 and j % 2, (n, v)
    return a // 2 - 1, b // 2, i // 2, j // 2


def following(q):
    a, b, i, j = q
    if a == 0:
        return b, 1, i, 0
    if a == 1:
        return 0, b, 1, i
    return tuple(([0] * a + [b, 1])[:4])


def chain(n, op, steps):
    path = [n]
    for _ in range(steps):
        n = op(n)
        if n is None:
            break
        path.append(n)
    return path


def test(path, op, counts, limit=14):
    for j in range(4, min(len(path), limit)):
        if path[j] % 2:
            break
    else:
        return
    b = op == B
    sign = -1 if b else 1
    a = chain(path[j], op, 36)
    assert len(a) == 37
    assert [x % 2 for x in a] == [1, 0, 0] * 12 + [1]
    d = [sign * (y - 2 * x) for x, y in zip(a, a[1:])]
    k = None
    for i, x in enumerate(a[::3]):
        q = ready(-sign * x % (1 << (x.bit_length() + 4)))
        if i:
            assert q == following(prev)
            assert d[3 * i - 1] == 1
        prev = q
        if k is None and (-sign * x % 4096 == 3003 or -sign * x % 16384 == 12015):
            k = 3 * i
    assert k <= 18
    counts[k] += 1
    cycle = [10, 5984, 1, 46, 23938, 1]
    if -sign * a[k] % 16384 == 12015:
        cycle = cycle[3:] + cycle[:3]
    assert d[k:] == (cycle * 6)[: len(d) - k]
    for i in range(k, 31, 3):
        transfer = 144133 if -sign * a[i] % 4096 == 3003 else 396497
        assert a[i + 6] == 64 * a[i] + sign * transfer


def main():
    for op, top in [(B, 1 << 14), (A, 1 << 13)]:
        counts = Counter()
        for n in range(1, top + 1):
            test(chain(n, op, 13), op, counts)
        print(
            op.__name__,
            "through",
            top,
            "entry delays starting at the first odd index >=4",
            dict(counts),
        )
    v = chain(5390, B, 28)
    assert v[4] == 45039
    print("sharp B example", v[:5], "gaps after 45039", [2 * x - B(x) for x in v[4:]])
    z = chain(42, B, 5)
    assert z == [42, 83, 88, 175, 304, 0]
    print("early odd terms", z)
    for x in (2 * mask(LONG), 93868, root(8) + 1099511627776):
        path = chain(x, B, 31)
        test(path, B, Counter(), 32)
        print(x, "parity", "".join(str(i % 2) for i in path))


if __name__ == "__main__":
    main()
