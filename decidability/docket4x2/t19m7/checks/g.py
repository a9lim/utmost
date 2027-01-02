from functools import lru_cache as memo
from itertools import product


def z(res):
    if res is None:
        return
    q, x = res
    if q == "A":
        return "A", "1" + x
    if q == "C":
        return "D", "0" + x
    assert q == "D" and x[0] == "0"
    return "A", P + x[1:]


def m(res):
    if res is None:
        return
    q, x = res
    if q == "C":
        return "C", "00" + x
    y = z(res)[1]
    if track:
        print("launch", q, x, "→", y)
    return z(g(y))


@memo(4096)
def g(w):
    if w == "111" + "0" * (4 - P.count("1")) + "1":
        return
    if not w:
        return "C", "1"
    if w.startswith("0"):
        return "C", "1" + w[1:]
    if "1" not in w[1:]:
        return
    k = w.index("1", 1) - 1
    v = w[k + 2 :]
    r = m(g(v))
    for _ in range(k):
        r = z(r)
    return r


def words(n):
    yield ""
    for i in range(1, n + 1):
        for x in product("01", repeat=i - 1):
            yield "".join(x) + "1"


track = False
if __name__ == "__main__":
    from collections import Counter

    for P in ("00", "10", "11"):
        c = Counter()
        g.cache_clear()
        for w in words(16):
            try:
                t = g(w)
            except RecursionError:
                print(P, "loop", w)
                break
            if t:
                q, x = t
                c[q, len(x) - len(w)] += 1
        print(P, c.most_common(14))
