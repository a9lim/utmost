from functools import lru_cache as memo
from itertools import product
from g import words
import g


def odd(w):
    return (len(w) - len(w.lstrip("1"))) % 2


def setp(p):
    global P, q, wall
    g.P = P = "1" * p + "0" * (2 - p)
    q = 4 - p
    wall = "111" + "0" * q + "1"
    h.cache_clear()
    g.g.cache_clear()


@memo(4096)
def h(w):
    i = len(w) - len(w.lstrip("1"))
    if i % 2 == 0:
        return P + "0" * i + "1" + w[i + 1 :]
    if w == wall or (P == "00" and w == "11111000010010000100010001"):
        return
    if "1" not in w[1:]:
        return
    k = w.index("1", 1) - 1
    v = w[2 + k :]
    if not odd(v):
        j = len(v) - len(v.lstrip("1"))
        assert k > 0
        return "1" * k + P + "0" * (2 + j) + "1" + v[j + 1 :]
    x = h(v)
    if x:
        y = h(x[1:])
        if y:
            return "1" * (k + 1) + y


def runs(w):
    from itertools import groupby

    return ((0,) if w.startswith("0") else ()) + tuple(len(list(gg)) for _, gg in groupby(w))


if __name__ == "__main__":
    from collections import Counter

    for p in (0, 1, 2):
        setp(p)
        c = Counter()
        for w in words(19):
            try:
                t = h(w)
            except RecursionError:
                print(p, "loop", w)
                break
            if not t:
                continue
            if len(w) <= 10:
                b = g.z(g.z(g.g(w)))
                assert b and b[1] == t, (w, b, t)
            if odd(w):
                val = (len(t) - len(w), odd(t[1:]))
                if not c[val]:
                    print(p, val, w, t, runs(t[1:]))
                c[val] += 1
        print(c.most_common(14))
