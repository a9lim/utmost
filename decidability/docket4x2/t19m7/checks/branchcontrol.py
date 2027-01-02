"""A constant width selector between two maps of the queue timer."""

from timer import *

BLANK = ["+01", "+11"]
SHIFT = [".01", ".00"]


def first(k):
    return compile_map([2 * i + 1 for i in range(k)])


def last(f0, f1):
    return compile_map([item for a, b in zip(f0, f1) for item in (b, a)])


def select(k, f0, f1, b):
    return first(k) + (SHIFT if b else BLANK) + last(f0, f1)


def check():
    for k in range(1, 9):
        u = [(i + 1) % k for i in range(k)]
        v = [(2 * i + 1) % k for i in range(k)]
        for b, p in enumerate([u, v]):
            cmds = select(k, u, v, b)
            for i, j in enumerate(p):
                assert play(cmds, timer(i)) == timer(j)
            if k in [1, 2, 7] and b == 0:
                t = ("0", *["01"] * (2 * (k - 1)), "FF")
                print("raw selector", k, raw(t, cmds + END), flush=True)
        a, c = [stream(wire(encode(select(k, u, v, b)))) for b in (False, True)]
        print(k, len(a), sum(x != y for x, y in zip(a, c)), flush=True)


if __name__ == "__main__":
    check()
