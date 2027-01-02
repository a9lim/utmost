"""Invert the partial prefix evaluator, length by length."""

from row import *
from functools import lru_cache


@lru_cache(maxsize=160000)
def back(y):
    if len(y) < 3:
        return ()
    if y[0] == "0":
        i = y.find("1")
        if i < 2 or i % 2:
            return ()
        return ("1" * (i - 2) + "0" + y[i + 1 :],)
    a = {y[1:]}
    n = 0
    out = []
    while a:
        n += 1
        a = {r for v in a for r in back(v)}
        for w in a:
            for j in range(len(w) - len(w.lstrip("1")) + 1):
                for v in back(w[j:]):
                    out.append("1" * (2 * n - 1) + "0" * (j + 1) + "1" + v)
    return tuple(out)


def path(s, t):
    todo = {t: ""}
    done = set()
    while todo:
        v, p = todo.popitem()
        if v == s:
            assert rawact(p, s) == t
            return p
        if len(v) <= len(s) or v in done:
            continue
        done.add(v)
        if v[0] == "1":
            todo[v[1:]] = "0" + p
        for y in back(v):
            todo[y] = "T" + p


def test():
    print("preimage", back(S))
    for g, p in zip(G, P):
        print("P", g, path(S, S + g), p, flush=True)
        for t in (S + U + g, S + g + U, S + g + U + g):
            print("target", t, path(S, t), back.cache_info(), flush=True)


if __name__ == "__main__":
    test()
