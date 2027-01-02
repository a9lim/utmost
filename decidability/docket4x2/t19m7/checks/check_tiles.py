"""Cross-check M7Tiles, M7Recursive and M7Pass against the machine.

python3 check_tiles.py
python3 check_tiles.py --argument PRPRRPRRPR
python3 check_tiles.py --program 0010000
"""

from itertools import product
from collections import Counter
import re
import sys
from check_common import LONG, flip
from check_sister import TABLE, simulate
from check_fib import value
from fibloop import calc
from fibtiles import bitstring, physical
from strip7 import excursion


def key(i):
    return "P" + "R" * (2 * i + 1) + "PRRPRRPR"


def loop(y):
    return (
        isinstance(y, list) and len(y) == 1 and re.fullmatch("PR(?:RR)*PRRPRRPR", y[0]) is not None
    )


def play(w, verbose=False):
    q, x = "D", ""
    for i, b in enumerate(w):
        if verbose:
            print(i, b, q, x)
        if b == "1":
            if q == "C":
                x = "R" + x
                continue
            t, path = calc(x, record=verbose)
            assert t != "fuel"
            if verbose:
                print("    call", x, "=>", t)
            if t is None:
                return "halt"
            if isinstance(t, list):
                assert loop(t)
                return "drift"
            q, x = t
        q, x = ("D", "P" + x) if q == "C" else ("C", x)
    return "sweep"


def real(w, fuel=100000):
    a = bytearray(321) + bytearray(map(int, w))
    i = 320
    q = 2
    for s in range(fuel):
        if i == len(a):
            return "sweep", s
        if not i:
            return "deep", s
        t = TABLE[q][a[i]]
        if t is None:
            return "halt", s + 1
        a[i], d, q = t
        i += d
    return "fuel", s + 1


def compare(w):
    result = play(w)
    tag, s = real(w)
    assert tag == result or (tag == "deep" and result == "drift"), (w, tag, result)
    return result


def argument(w, show=False):
    l = "1" + bitstring(w)
    y, path = calc(w, record=show)
    q, t, d, u = excursion(l, q=0, fuel=150000, limit=len(l) + 120)
    if show:
        print("Left half nearest first", l)
        print("Calls", path)
        print("Result", y, "direct", q, t)
    if y is None:
        assert q == "halt"
        return "halt"
    if isinstance(y, list):
        assert loop(y) and q == "deep", (w, y, q)
        return "loop"
    assert isinstance(y, tuple) and q == y[0].lower() and physical(y) == u.rstrip("0")
    assert value(u) > value(l)
    return y[0]


def check():
    c = Counter()
    for n in range(15):
        for p in product("01", repeat=n):
            w = "".join(p)
            c[compare(w)] += 1
            if w.startswith("00"):
                assert simulate(flip(w[2:]))[0] == play(w)
    assert compare("00" + flip(LONG)) == "halt"
    print("Right programs", sum(c.values()), dict(c))
    c = Counter()
    for n in range(15):
        for p in product("PR", repeat=n):
            c[argument("".join(p))] += 1
    print("Left arguments", sum(c.values()), dict(c))
    for j in range(30):
        assert calc(key(j))[0] == [key(j)]
    for j, n, s in product(range(5), [0, 1, 2, 7, 30, 70], ["", "RRP", "RPPPR", "RPPPPR"]):
        t = key(j) + "PR"
        a, _ = calc(t + s)
        w = t + "P" * n + s
        b, _ = calc(w)
        if a is None:
            assert b is None and s == ""
        elif isinstance(a, list):
            assert b == a == [key(1)] and s == "RRP"
        else:
            assert b == (a[0], "P" * n + a[1])
        argument(w)
    print("30 self-calls and 120 passes checked")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    elif len(sys.argv) == 3 and sys.argv[1] == "--program":
        print(play(sys.argv[2], True))
    elif len(sys.argv) == 3 and sys.argv[1] == "--argument":
        argument(sys.argv[2], True)
    else:
        raise SystemExit(__doc__)
