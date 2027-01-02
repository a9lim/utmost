"""Exact inverse of all full-weight trit returns."""

from tripending import *
from check_joint import TEN
from triring import tw, words, strings
from collections import Counter
import sys


def back(w):
    if not w or w[0] == "0":
        return
    if w[0] == "2":
        return "1" + w[1:]
    if w.startswith("10"):
        return "2" + w[2:]
    v = back(w[1:])
    if v is not None:
        return "0" + v


@lru_cache(maxsize=360000)
def pred(tag, w):
    out = []

    def add(x):
        out.append("1" + x)
        out.extend("0" + u for u in pred("N", x))

    if tag == "N":
        for v in pred("D", w):
            for x in pred("D", v):
                add(x)
        return tuple(out)
    if not w:
        return ()
    a, v = w[0], w[1:]
    if a == "2":
        x = back(v)
        if x is not None:
            out.append("2" + x)
    u = back(w)
    if u is not None:
        z = back(u)
        if z is not None:
            out.extend("0" + x for x in pred("D", z))
    if a == "1":
        u = back(v)
        if u is not None:
            for x in pred("N", u):
                add(x)
    if a == "0":
        for u in pred("N", v):
            for x in pred("D", u):
                add(x)
    return tuple(out)


def selftest(n):
    count = 0
    for w in words(n):
        t, x, k = eat(w)
        if t == "H" or k:
            continue
        assert w in pred(t, x), (w, t, x)
        count += 1
    print(count, "forward checks")
    m = 0
    for w in words(n):
        for t in "DN":
            p = pred(t, w)
            for x in p:
                assert eat(x) == (t, w, 0), (x, t, w, eat(x))
                assert tw(x) + 1 == tw(w) + (t == "N")
                m += 1
    print(m, "backward checks")


def tree(x, show=False, cap=1000):
    v = [x]
    c = Counter()
    e = {}
    for w in v:
        a = tw(x) - tw(w)
        c[a] += 1
        e.setdefault(a, w)
        if show and len(c) < 6:
            print(a, len(pred("D", w)), w)
        v.extend(pred("D", w))
        if len(v) > cap:
            return None
    d = max(c)
    return d, e[d], len(v)


if __name__ == "__main__":
    selftest(20)
    for w in [TEN, TEN[:30], TEN[:15], "1122011210020111202001212122"]:
        print("tree", tree(w, True))
        for v in graph(w)[1][:6]:
            print(v[:17], len(pred("D", v)), tree(v))
