"""Invert symbolic T19 on both resolved answers and unfinished calls."""

from triinverse import *
from tricylinder import act
from trifoot import pre, P, B, S, feed, eat
from triwrite import effect
from time import time


@lru_cache(maxsize=40000)
def prehit(s, k):
    if not s:
        return ("",) if not k else ()
    a, v = s[0], s[1:]
    out = []
    if a == "0":
        return tuple("0" + x for x in prehit(v, k))
    for j in range(k + 1):
        if a == "1":
            y = prehit(v, j)
        else:
            assert a == "t"
            y = [w for l in range(j + 1) for z in prehit(v, l) for w in precise("D", z, j - l)]
        if j == k:
            out.extend("1" + x for x in y)
        for x in y:
            out.extend("0" + z for z in precise("N", x, k - j))
    return tuple(out)


@lru_cache(maxsize=20000)
def precise(t, x, k):
    if t == "H":
        return prehit(x, k)
    if k == 0:
        return pred(t, x)
    v = act("1", k)[0]
    return tuple(u[:-1] for u in pred(t, x + v) if u.endswith("1") and eat(u[:-1]) == (t, x, k))


def ps(a, w, r, n):
    if n == 0:
        if (a, w) == r:
            yield ""
        return
    for t, x, d in pre(a, w):
        for p in ps(t, x, r, n - 1):
            yield p + d


def stacks(w):
    if not w:
        yield ""
        return
    if w[-1] == "1":
        for s in stacks(w[:-1]):
            yield "t" + s
    elif len(w) >= 2:
        for s in stacks(w[:-2]):
            yield w[-2] + s


def codein(v):
    # H(S q(a suffix)) = V H(S q(suffix)).
    for z in prehit(v + S, 1):
        if z.startswith(S):
            a = back(z[len(S) :])
            if a is not None and feed(S, 1, a) == ("H", v + S, 1):
                yield a
    for z in prehit(v + S, 0):
        if z.startswith(S) and not z[len(S) :].strip("1"):
            a = "0" * (len(z) - len(S))
            if feed(S, 1, a) == ("H", v + S, 1):
                yield a


def allcodes(n):
    cnt = Counter()
    e = {}
    for w in ps("N", P + B * n, ("N", P), 9 * n):
        cnt["program"] += 1
        for v in stacks(w):
            cnt["stack"] += 1
            for a in codein(v):
                cnt["code"] += 1
                e[a] = v
                if cnt["code"] < 12:
                    print("code", a, v, w, flush=True)
    print(n, cnt, len(e), flush=True)
    return e


def test(n=18):
    c = Counter()
    for x in words(n):
        t, s, k = eat(x)
        assert x in precise(t, s, k), (t, s, k, x)
        c[t] += 1
    print("inverse checked", c, flush=True)


if __name__ == "__main__":
    test(18)
    for n in range(1, int(sys.argv[1]) + 1):
        allcodes(n)
