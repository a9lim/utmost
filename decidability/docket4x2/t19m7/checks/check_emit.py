"""Generate a program using the 24-bit reader, then execute it.

python3 check_emit.py
python3 check_emit.py AABA 8
python3 check_emit.py AABAA
"""

from itertools import product
from collections import Counter
import sys
from check_counter import physical
from check_sister import simulate, predict, flip, jopen
from check_serial import V, S, G
from rowcode import Q, P0, L, rawact

X = "1110000101001000100010"
R = "100101110000001000100010"
SWITCH = "111000000101001000101011010110010"
LIT = {"A": "100101", "B": "1101101101100101"}
BLOCK = {"A": G[1], "B": G[1] * 2 + G[0]}
END = "0"
PRE = G[0] + X + G[0]


def cost(s):
    return len(s) + 2 * s.count("B") + 2


def program(s, n):
    return V * n + PRE + "".join(BLOCK[i] for i in s) + R + END


def odd_run(s):
    return any(len(t) % 2 for t in s.split("B"))


def expect(s, n):
    return "halt" if n < cost(s) or odd_run(s) else "sweep"


def check(s, n=None, show=False):
    if n is None:
        n = cost(s)
    assert n >= 0
    w = program(s, n)
    mode = expect(s, n)
    v = "".join(LIT[i] for i in s)
    assert len(w) == 87 + 24 * n + 22 * s.count("A") + 64 * s.count("B")
    if n >= cost(s):
        converted = V * (n - cost(s)) + G[0] * (2 * cost(s) + 1) + SWITCH + "1" + v + END
        assert jopen(w) == jopen(converted)
        out = rawact(Q + L + P0, v + END)
        assert bool(out) == odd_run(s)
        if out:
            assert out.startswith(S)
        if show:
            print("after", cost(s), "passes, generated", v or "(empty)")
    tag, log = predict(w)
    assert mode == tag and len(log) == (3 if tag == "halt" else 1)
    actual, steps, sites = simulate(w)
    assert actual == mode and [u for _, u in sites] == log
    stop, t = physical("T", w)
    assert (stop == "halt") == (mode == "halt"), (s, n, stop)
    if mode == "halt":
        assert t == steps - 292
    if show:
        print("T19 in A on", "1110[1]11" + w, stop, "at step", t)
        print("M7 in A on", "1[1]" + flip(w), mode, "at step", steps)
        for t, y in sites:
            print("step", t, "program", y)
    return stop, actual


def tests():
    c = Counter()
    for i in range(4):
        for xs in product("AB", repeat=i):
            s = "".join(xs)
            for n in (0, cost(s) - 1, cost(s), cost(s) + 2):
                c[check(s, n)] += 1
    for s in ("AAABB", "AABAA", "ABABA", "BABAB", "A" * 9, "BBBAAB", "AABBAA", "AABAABAABA"):
        c[check(s)] += 1
    print(sum(c.values()), "inputs on both machines", dict(c))


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    if len(sys.argv) > 1:
        check(sys.argv[1], *map(int, sys.argv[2:]), show=True)
    else:
        tests()
