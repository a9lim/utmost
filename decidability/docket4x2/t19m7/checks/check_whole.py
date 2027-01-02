"""Test whole-word P orbits and the exact reduction to M7."""

from collections import Counter

from check_common import LONG
from check_sister import jopen, predict, simulate
from doubled7 import B, bits, mask, root


def step(w, count):
    for _ in range(count):
        w = jopen(w)
        if w is None:
            break
    return w


def certificate(x, y):
    d = len(y) - len(x)
    for i in range(len(x) + 1):
        if x[:i] == y[:i] and x[i:] == y[i + d :]:
            u, t = x[:i], y[i : i + d]
            assert d % 2 == 0 and d > 0
            assert step(u, d // 2) == u + t
            assert step(u + "00101", d) == u + t + t + "00101"
            return i, t


def fate(w, cap=32):
    path = []
    for _ in range(cap):
        if w is None:
            return "fail", path
        if w.startswith("0"):
            assert step(w, 3) == "0" + "01" * 3 + w[1:]
            return "zero", path + [w]
        for x in path:
            if certificate(x, w):
                return "stable", path + [w]
        path.append(w)
        w = jopen(w)
    raise RuntimeError(("uncertified", path))


def output(n):
    v = [n]
    for _ in range(4):
        v.append(B(v[-1]))
    if (v[1] | v[3]) % 2:
        return "zero"
    for _ in range(40):
        if v[-1] == 0:
            return "fail"
        if v[-1] % 2:
            return "zero"
        if any(v[-1] % (1 << (14 + 2 * j)) == root(j) for j in range(32)):
            return "stable"
        v.append(B(v[-1]))
    return "unknown"


def verify(w, c, table=False):
    mode, path = fate(w)
    if w.startswith("1"):
        n = mask(w[1:])
        assert mode == output(n), (w, mode, path)
        for i, p in enumerate(path):
            if p.startswith("0"):
                break
            assert mask(p) == 2 * n
            n = B(B(n))
    if mode == "stable":
        a = step(w, 2)
        assert a.startswith("11")
        v = a[2:]
        assert predict(v)[0] == "drift"
        for i in range(7):
            assert a == "11" + v
            a = jopen(a)
            for _ in range(2):
                g = jopen(v)
                assert g.startswith("1")
                v = g[1:]
    c[mode] += 1
    n = 2 * mask(w)
    second = B(B(n)) % 2 == 1
    front = fate("11" + w)[0] == "zero"
    m = predict(w)[0]
    assert (front or second) == (m == "halt")
    if second and not front:
        c["second_only"] += 1
    if table:
        assert simulate(w)[0] == m
        c["raw"] += 1
    c["longest"] = max(c["longest"], len(path))


def main():
    c = Counter()
    for i in range(1, 1 << 17):
        verify(bin(i)[3:], c, i < 1 << 12)
    verify(LONG, c, True)
    print(dict(c))
    for w in [
        "1010",
        "11" + "1010",
        "11" + "1000010001010",
        "1" + bits(3157),
        "11" + bits(54612 // 2),
        "11" + LONG,
    ]:
        m, p = fate(w)
        print(w, m, len(p), "terms", p[:4])
    for n in range(1 << 14):
        a = B(B(B(n)))
        tag = fate("1" + bits(a))[0]
        v = n
        for _ in range(30):
            if not v:
                break
            v = B(v)
        assert (tag == "fail") == (v == 0)
    print("Failure vs B zero tested through 16383")


if __name__ == "__main__":
    main()
