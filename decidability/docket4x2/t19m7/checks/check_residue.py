"""Cross-check the T19 record criterion and M7 loop/sweep switches."""

from collections import Counter
from itertools import product
from check_joint import word
from check_sister import jopen, simulate
from doubled7 import B, mask, root
from negwords import h
from tricontrol import encode
from tripending import eat


def size(x):
    return 2 * len(x) + x.count("2")


def tail(j):
    return "12"[j % 2] + "0" * (j // 2)


def match(z, r):
    if not r:
        return
    tag, y = r
    if tag == "D":
        if y == "1" + z:
            return "direct", "1"
        if y.startswith("0") and h(y[1:]) == ("N", z):
            return "late", "1"
    elif h(y) == ("D", "0" + z):
        return "early", "0"


def code(a, s, c):
    return "1" * (2 * a + 1) + "00" + s + c + "0"


def inspect(z, found, counts):
    tag, x, d = eat(z)
    assert h(z) == (None if tag == "H" else (tag, x))
    counts["trits"] += 1
    if tag != "H":
        return
    s = encode(x, 0)[2:-1]
    assert len(s) + d == size(z)
    counts["hits"] += 1
    for a in range(7):
        r = word("1" * (2 * a + 1) + "00" + s, False)
        if r[0] == "hit":
            r = None
        j = 2 * a + 1 - d
        if j >= 0:
            assert r == h(z + tail(j)), (r, a, z, s)
        b = match(z, r)
        counts["tested"] += 1
        if b:
            kind, c = b
            assert j >= 0
            w = code(a, s, c)
            n = 2 * mask(w)
            assert B(n) == n and jopen(w) == "1" + w + "1"
            assert n.bit_length() == size(z + tail(j)) + 3
            assert s not in found
            found[s] = z, n
            counts[kind] += 1
            assert n == root(len(z) - 4)


def switches(r):
    s = "00100010" + "00" * r
    for m in range(7):
        for c in "10":
            w = code(m, s, c)
            n = 2 * mask(w)
            if c == "0":
                assert B(n) == 0
            elif m:
                assert B(n) > 0 and B(n) % 2 == 0 and B(B(n)) % 2 == 1
            mode, _, log = simulate(w)
            if c == "0":
                assert mode == "sweep" and len(log) == 1
            elif m:
                assert mode == "halt" and len(log) == 2
            else:
                assert mode == "drift" and B(n) == n == root(r)


def main():
    c = Counter()
    found = {}
    for i in range(11):
        for x in product("012", repeat=i):
            inspect("".join(x), found, c)
    print(dict(c))
    for s, (z, n) in found.items():
        print("z", z, "pending", s, "n", n)
    for r in range(50):
        switches(r)
    print("700 physical tests, 50 fixed points, both penultimate bits and seven scales")


if __name__ == "__main__":
    main()
