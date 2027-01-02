"""Finite case classification for the parameterized gap probes on T19."""

from collections import Counter
from itertools import product
from pattern_obstruction import H, leading
import re, sys

moving = re.compile("11111000010001(?:00)*010")


def fate(w, cap=80):
    if w is None:
        return "stop", 0
    if w.startswith("1110"):
        return "zeros", 0
    assert w.startswith("1111")
    s = w[2:]
    for i in range(cap):
        if s is None:
            return "stop", i
        if not leading(s) % 2:
            assert s[:2] == "11" and "0" in s
            return "alternating", i
        if moving.match(s):
            return "ones", i
        s = H(s)
    return "unknown", cap


def run(n, end1=False):
    a = Counter()
    ex = {}
    m = 0
    for i in range(n + 1):
        for j, t in enumerate(product("01", repeat=i)):
            if end1 and i and t[-1] == "0":
                continue
            if j % 16384 == 0:
                H.cache_clear()
            v = "".join(t)
            fs = []
            for k in (1, 2):
                x = H("111" + "0" * k + "1" + v)
                f, b = fate(x)
                fs.append(f)
                assert f != "unknown", (v, k, x)
                a[f, b] += 1
                if b > m:
                    print("record", b, k, v, f, flush=True)
                    m = b
                ex.setdefault((f, b), (k, v))
            assert "zeros" in fs or fs == ["stop", "stop"]
    print(n, sum(a.values()), sorted(a.items()), flush=True)
    for f in ("zeros", "ones", "stop", "alternating"):
        print(f, sum(a[k] for k in a if k[0] == f), max(b for z, b in a if z == f))


if __name__ == "__main__":
    run(int(sys.argv[1]), "ones" in sys.argv)
