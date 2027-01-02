"""Finite samples of actual nonbase calls after passing to J or T."""

from calls import valid
from iterate import calls, parts, d
from itertools import product
from pathlib import Path
import sys


def edges():
    for path in ("ordered_L.txt", "lex5.txt"):
        for line in open(path):
            w, x = line.split()
            yield from calls(w)
            yield from calls(x)
            yield from calls(w[2:])
    for i in range(2, 18):
        for bits in product("01", repeat=i - 2):
            yield from calls("1" + "".join(bits) + "1")


def sample():
    s = set(edges())
    return sorted(s, key=lambda t: (len(t[0]) - len(t[1]) > 0, max(map(len, t)), t))


if __name__ == "__main__":
    data = sample()
    for w, x in data:
        if sys.argv[1] == "T":
            w, x = d("1" + w), d("1" + x)
        print(w, x)
