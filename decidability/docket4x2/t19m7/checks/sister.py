"""M7 uses T19's closed-prefix instruction set and can restart at the left edge."""

from automaps import R, rawact, jopen
from carry import S, Q, D, signal
from itertools import product
from functools import lru_cache
import re


def flip(w):
    return w.translate(str.maketrans("01", "10"))


@lru_cache(120000)
def inner(w):
    i = w.find("1")
    if i < 0:
        return
    t = w[i + 1 :]
    if i % 2:
        return "0" + "1" * (i + 1) + "0" + t
    for _ in range(i // 2 + 1):
        t = inner(t)
        if not t:
            return
    return "0" + t


def step7(w):
    i = w.find("1")
    if i < 0 or i % 2:
        return
    v = inner(w)
    return v and v[1:]


def step(w):
    i = w.find("0")
    if i < 0 or i % 2:
        return
    if i == 0:
        v = step7(flip(w))
        return v and flip(v)
    return jopen(w[1:])


def drift(w):
    return re.match("110000100010(?:00)*10", w) is not None


def follow(w, n=35, trace=False):
    for i in range(n):
        if trace:
            print(i, w[:62])
        if drift(w):
            return "drift", i
        j = w.find("0")
        if j < 0:
            return "more", i, w
        if j % 2:
            return "halt", i
        w = step(w)
        if w is None:
            return "need", i
    return "long", n, w


def verify(n):
    cnt = 0
    for m in range(n + 1):
        for v in product("01", repeat=m):
            w = "".join(v)
            y = jopen(w)
            z = inner("0" + flip(w))
            assert z == ("0" + flip(y) if y else None), (w, y, z)
            if w.startswith("1"):
                u = step7(flip(w))
                assert u == (flip(step(w)) if step(w) else None)
            cnt += 1
    print(cnt, "checked", flush=True)


if __name__ == "__main__":
    for w in R + [S, signal]:
        print(w, follow(w))
    verify(15)


def look(states=(S, signal), depth=25, cap=180000, width=30):
    todo = [(*states, "")]
    seen = set()
    for i in range(depth + 1):
        more = []
        for a, b, h in todo:
            if (a, b) in seen:
                continue
            seen.add((a, b))
            if a.startswith(b) or b.startswith(a):
                continue
            for z in ("T0",):
                x, y = rawact(z, a), rawact(z, b)
                if x and y:
                    if drift(x) and y.find("0") > 0 and y.find("0") % 2:
                        return h + z, False, x, y
                    if drift(y) and x.find("0") > 0 and x.find("0") % 2:
                        return h + z, True, x, y
            for z in "T0":
                x, y = rawact(z, a), rawact(z, b)
                if not x or not y:
                    continue
                more.append((x[:width], y[:width], h + z))
        if not more or len(seen) > cap:
            break
        todo = more
    print("none", i, len(seen), flush=True)
