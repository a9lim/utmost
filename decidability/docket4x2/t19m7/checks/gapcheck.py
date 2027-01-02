"""Cross-check gapclass via the factored difference-bit rules."""

from difference import reduced, d, und
from gapclass import fate
from itertools import product
from collections import Counter
import re, sys


def h(w):
    y = reduced(d(w))
    return None if y is None else und("0" + y)


def classify(x):
    for i in range(80):
        if x is None:
            return "stop", i
        if x.startswith("1110"):
            return "zeros", i
        assert x.startswith("1111")
        p = x[2:]
        if not (len(p) - len(p.lstrip("1"))) % 2:
            return "alternating", i
        if re.match("11111000010001(?:00)*010", p):
            return "ones", i
        t = h(p)
        x = None if t is None else "11" + t
    assert False


def main(n):
    counts = Counter()
    for i in range(n + 1):
        for t in product("01", repeat=i):
            v = "".join(t)
            for k in (1, 2):
                counts[classify(h("111" + "0" * k + "1" + v))] += 1
    print(n, sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    main(int(sys.argv[1]))
