"""Look for repeatable operations on prefixes, treating the tail as opaque."""

from blocks import *
from functools import lru_cache


@lru_cache(120000)
def calc(x):
    # Return None if the rule needs to read past the fixed prefix.
    k = x.find("1")
    if k < 0:
        return
    if k % 2 == 0:
        if k + 1 == len(x):
            return
        return "1" + "0" * (k + 1) + "1" + tau(x[k + 1 :])
    j = x.find("1", k + 1)
    if j < 0 or x == "01011":
        return
    a = calc(x[j + 1 :])
    if a is None:
        return
    a = "0" * (j - k - 1) + a
    for _ in range((k + 1) // 2):
        a = calc(a)
        if a is None:
            return
    return "0" + a


def act(p, w):
    for i in p:
        w = "0" + w if i == "0" else calc(w)
        if w is None:
            return
    return w


def cycle(w, p="T0", n=7):
    for j in range(len(w) + 1):
        a = w[:j]
        x = act(p * n, a)
        if x and x.startswith(a):
            words = [a]
            for i in range(1, n):
                words.append(act(p, words[-1]))
            return words, x[j:]


def look():
    w = "0100011111011111110011"
    for i in range(9):
        w = L(1, w)
    for i in range(7):
        a, b = cycle(w)
        print(i, a[0], len(a[0]), b)
        w = L(1, w)


if __name__ == "__main__":
    look()


def make_phases():
    w = "000001000110011111"
    vs = [act("T0" * i, w) for i in range(7)]
    a = [cycle(v)[0][0] for v in vs]
    return a


def getmap(a, ww):
    q = []
    for w in ww:
        v = [i for i, y in enumerate(a) if w.startswith(y)]
        if len(v) != 1:
            return
        q += v
    return tuple(q)


def test(a, depth=12, width=40, cap=180000):
    old = {}
    z = {tuple(a): ""}
    maps = {}
    for i in range(depth + 1):
        next = {}
        for ww, p in z.items():
            f = getmap(a, ww)
            if f not in maps and f is not None:
                maps[f] = p
            for b in "0T":
                w = tuple(act(b, x) for x in ww)
                if None in w:
                    continue
                h = tuple(x[:width] for x in w)
                if h in old:
                    continue
                if len(set(h)) < 2:
                    continue
                old[h] = p + b
                next[h] = p + b
        z = next
        if not z or len(old) > cap:
            break
    print(i, len(old), len(maps))
    return maps


def maps_subset(m, subset):
    fns = {f: p for f, p in m.items() if len(set(f)) >= len(subset)}
    got = {subset: ""}
    front = [subset]
    while front:
        h = front.pop(0)
        for f, p in fns.items():
            b = tuple(f[i] for i in h)
            if b in got or len(set(b)) != len(h):
                continue
            got[b] = got[h] + p
            front.append(b)
    return {f: p for f, p in got.items() if set(f) == set(subset)}


def classify(m):
    from itertools import combinations

    for k in range(7, 2, -1):
        a = []
        for q in combinations(range(7), k):
            g = maps_subset(m, q)
            if len(g) > 1:
                a.append((len(g), q))
        print(k, sorted(a, reverse=True)[:5])
