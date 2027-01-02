"""Cross-check T19 trit histories, the single-bit extension reduction,
the three-bit halting prefix, and actual M7 tape examples.
"""

from functools import cache
from itertools import product

from doubled import code
from doubled7 import B, mask
from check_joint import TEN
from check_sister import jopen, simulate
from tricontrol import chain


def encode(x):
    return int("1" + "".join(("11", "00", "001")[int(d)] for d in x) + "00", 2)


def program(x, j):
    return "1" + "".join(("00", "11", "011")[int(d)] for d in x[::-1]) + "0" + "1" * j + "0"


@cache
def parse(n):
    assert not B(n)
    if not n:
        return None, 0
    if n % 2 or B(n // 4):
        x, i = parse(n // 2 if n % 2 else B(n // 4))
        return x, i + 1
    x, i = parse(n // 4)
    if x is None:
        return ("0" * (i // 2) if i % 2 else "2"), 0
    return x + str(1 + i % 2) + "0" * (i // 2), 0


@cache
def value(x):
    if x is None:
        return 1
    result = chain(x)
    return 2 * code(result[1]) if result else None


def predict(n):
    x, i = parse(n)
    t = value(x)
    return (t << i) if t else None


def scripts(size=9):
    count = 0
    for m in range(size + 1):
        for row in product("012", repeat=m):
            x = "".join(row)
            n = encode(x)
            assert not B(n) and parse(n) == (x, 0)
            h = chain(x)
            for j in range(6):
                w = program(x, j)
                assert 2 * mask(w) == n + (1 << len(w))
                expected = None
                if h and h[0] <= j + 1 and j % 2:
                    expected = "1" + h[1].ljust(len(w), "0") + "1"
                assert jopen(w) == expected, (x, j, expected, jopen(w))
                count += 1
    print(count, "encoded trit programs, through", size, "trits")


def all_inputs(m=17):
    count = hits = 0
    for n in range(1 << m):
        if B(n):
            continue
        x, i = parse(n)
        if x and x[0] != "2":
            assert encode(x).bit_length() + i <= n.bit_length()
        s = predict(n)
        count += 1
        hits += s is not None
        for k in range(n.bit_length(), m + 9):
            b = B(n + (1 << k))
            parity = (i + (1 if x is None else x.count("2"))) % 2
            t = max(0, (2 << k) - s) if s and k % 2 == parity else 0
            assert b == t, (n, k, b, t, x, i, s)
    print(count, "failed B inputs through", m, "bits,", hits, "admit one more bit")


def soon(w):
    x = jopen(w)
    if not x or x[0] == "0":
        return bool(x)
    y = jopen(x[1:])
    return bool(y and y[0] == "0")


def pair(m=16):
    for i in range(1, 1 << (m + 1)):
        w = bin(i)[3:]
        assert bool(jopen(w)) == (soon(w) or soon("101" + w))
        assert bool(jopen(w)) == (soon("11" + w) or soon("101" + w))
    print(i, "words with both prefix pairs")


def budgets():
    from pathlib import Path
    from check_down import check_word, width

    log = Path("downblanks50.log").read_text().splitlines()[1:]
    old = Path("downall50.log").read_text().splitlines()[1:]
    assert len(log) == len(old) == 51
    for new, row in zip(log, old):
        d, a, x, *counts = new.split()
        assert d == row.split()[0]
        assert int(a) == len(counts)
        assert sum(map(int, counts)) == int(row.split()[1])
        if not counts:
            continue
        x = x.replace("-", "")
        assert width(x) == int(d)
        assert check_word(x) == (int(a) - 1, "hit")
        h, _ = chain(x)
        assert h == int(a)
        n = encode(x)
        assert min(j for j in range(h + 1) if B(n + (1 << (j + n.bit_length())))) == h - 1 + h % 2
    print("All maximum hit costs checked. First nine-blank hit", log[48].split()[2])


def tapes():
    for x in ("", "2", "112", TEN):
        h = chain(x)
        n = encode(x)
        print("trits", x or "empty", "code", n, "blanks", h and h[0])
        for j in range(3) if x != TEN else (7, 8, 9, 10, 11):
            w = program(x, j)
            a = simulate(w)
            b = simulate("101" + w)
            success = bool(h and h[0] <= j + 1 and j % 2)
            assert success == any(z[0] == "halt" and len(z[2]) <= 2 for z in (a, b))
            if success:
                assert a[2][1][1] == h[1].ljust(len(w), "0") + "1"
            else:
                assert a[0] == b[0] == "sweep"
            print(" j", j, "bits", len(w), *(s for z in (a, b) for s in z[:2]))


if __name__ == "__main__":
    budgets()
    tapes()
    pair()
    scripts()
    all_inputs()
