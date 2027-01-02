"""Generate second calls with a long run or a growing tail."""

from calls import H, edges, valid
from random import choices, randint, choice, seed, shuffle
from itertools import product
from collections import Counter


def inputs(count=60000):
    seed(23)
    for i in range(2, 19):
        for v in product("01", repeat=i - 2):
            yield "1" + "".join(v) + "1"
    for i in range(count):
        v = "1" * (2 * randint(0, 6) + 1) + "0" * randint(1, 8) + "1"
        for j in range(randint(0, 12)):
            v += choice(("01", "0001", "11", "1", "001", "011", "00001"))
        yield v
        v = "1" * (2 * randint(1, 6) + 1) + "0" * (2 * randint(1, 4)) + "1" + "01" * randint(0, 6)
        for j in range(randint(0, 8)):
            v += "0" * choice((0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 5, 7)) + "1"
        yield v
        if i % 5000 == 0:
            H.cache_clear()


def data():
    grow = []
    other = []
    for v in inputs():
        for w, x in edges(v):
            if x != v:
                if len(x) >= len(w):
                    grow.append((w, x))
                else:
                    other.append((w, x))
    shuffle(grow)
    shuffle(other)
    s = dict.fromkeys(
        grow[:5500]
        + other[:3800]
        + [tuple(x.split()) for x in open("ordered_L.txt").readlines()[:2300]]
    )
    for e in s:
        assert valid(*e)
        yield e


if __name__ == "__main__":
    for w, x in data():
        print(w, x)
