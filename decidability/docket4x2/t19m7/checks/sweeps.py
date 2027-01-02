"""One fixed-point record and an exact symbolic pass through a long string."""

from history import rawact, residual, inst
from check_control import wire
from collections import Counter

MOVE = "0T00T00"
S = "111111000010001010"
G = "110101011"
READ = "0TT"
DATA = "0111110000100"
OTHER = "1100000111000"


def strip(y, g=G):
    n = 0
    while y.endswith(g):
        y = y[: -len(g)]
        n += 1
    return y, n


def sweep(p, x, g=G, v=DATA, k=5):
    u = rawact(p, x + g * k + v)
    if not u:
        return
    y, n = strip(u, g)
    if n < k - 2:
        return
    if y + g * (n + 1) != rawact(p, x + g * (k + 1) + v):
        return
    return y, n - k


def through(x, S0=G, depth=16, cap=60000):
    z = [(x + S0 * 3, "")]
    seen = set()
    for _ in range(depth):
        f = []
        for w, t in z:
            v = rawact("T", w)
            if v is None:
                p = t + "T"
                yield p
            for b, y in [("T", v), ("0", "1" + w)]:
                if y is None:
                    continue
                h, d = strip(y, S0)
                if h in seen:
                    continue
                seen.add(h)
                f.append((y, t + b))
        z = f
        if not z or len(seen) >= cap:
            return


def follow(x=S, n=12, d=16, cap=30000):
    table = {}
    for i in range(n):
        best = {}
        for p in through(x, depth=d, cap=cap):
            r = sweep(p, x)
            if r is None:
                continue
            y, t = r
            best.setdefault(y, (p, t))
        if not best:
            print("empty", i, len(x), x, flush=True)
            return
        y = min(best, key=len)
        p, t = best[y]
        print(i, len(x), len(best), p, t, len(y), y, flush=True)
        x = y


if __name__ == "__main__":
    follow()
