"""Audit the finite gap-state machine and compare both censuses."""

from collections import Counter
import csv
import sys
from random import Random

from doubled import A
from doubled7 import B


def tau(t):
    if not t:
        return 0
    j = 1
    while t % 2 == 0:
        t //= 2
        j = 3 - j
    return j


def compress(n, D):
    t, r = divmod(n, D)
    return r + tau(t) * D


def mate(n, D):
    t, r = divmod(n - 1, D)
    return D - 1 - r + tau(t + 1) * D


def step(n, D):
    v = B(n)
    g = 2 * n - v
    return (g, compress(v, D)) if g < D else (D, None)


def check_step(n, k):
    D = 1 << k
    assert 0 <= compress(n, D) < 3 * D and D <= mate(n + 1, D) < 3 * D
    assert step(n, D) == step(compress(n, D), D)
    a = n + 1
    y = A(a)
    g = (y - 2 * a) if y else D
    want = (g, mate(y, D)) if g < D else (D, None)
    assert step(mate(a, D), D) == want, (a, y, k)


def check_long(n, D):
    b = compress(n, D)
    for i in range(32):
        assert (n % 2, n == 0) == (b % 2, b == 0)
        g, s = step(b, D)
        assert step(n, D) == (g, s)
        if g >= D:
            return i
        n = B(n)
        b = s
    return 32


def audit(k):
    rng = Random(2034)
    for n in range(1 << k):
        for i in range(1, k + 1):
            check_step(n, i)
    print(k * (1 << k), "positive A and nonnegative B inputs with bounds")
    steps = Counter()
    for _ in range(2000):
        v = rng.randrange(1, 17)
        D = 1 << v
        u = rng.randrange(D)
        t = (2 * rng.randrange(4096) + 1) << rng.randrange(64)
        n = u + D * t
        steps[check_long(n, D)] += 1
    print("2000 high-suffix trajectories,", steps[32], "reached the horizon of 32")
    for j in range(80):
        r = 3 * (1 << (12 + 2 * j)) - 1092
        D = 1 << (14 + 2 * j)
        assert check_long(r + D * (1 << j), D) == 32
    print("80 live families lifted through 32 full untruncated iterations")


def rows(name):
    with open(name) as f:
        for x in csv.DictReader(f, delimiter=" "):
            q = {i: int(v) for i, v in x.items()}
            key = tuple(q.pop(i) for i in ("k", "tail", "parity"))
            yield key, q


def census():
    high = dict(rows("band_mirror.log"))
    low = dict(rows("band_count.log"))
    assert high.keys() == {key for key in low if key[1]}
    fields = "large odd_large six live odd_live".split()
    for key, v in low.items():
        k, t, b = key
        D = 1 << k
        assert sum(v.values()) - v["cycles"] == D // 2
        if t:
            assert v["zero"] == v["odd_zero"] == 0
            assert high[key] == {x: v[x] for x in fields}, (key, v, high[key])
        if k <= 12:
            c = Counter()
            for r in range(b, D, 2):
                start = n = r + t * D
                seen = {}
                odds = []
                while (s := compress(n, D)) not in seen and n:
                    seen[s] = len(seen)
                    if n % 2:
                        odds.append(len(seen) - 1)
                    if 2 * n - B(n) >= D:
                        c["odd_large" if odds else "large"] += 1
                        break
                    n = B(n)
                else:
                    if not n:
                        c["odd_zero" if odds else "zero"] += 1
                    elif not odds:
                        c["live"] += 1
                    elif odds[-1] >= seen[s]:
                        c["six"] += 1
                    else:
                        c["odd_live"] += 1
            assert all(c[x] == v[x] for x in v if x != "cycles"), (start, key, v, c)
    print(len(high), "positive-band rows agreed, full B checked for all three bands through D=4096")
    print("k even_weight halt live unresolved halt_share live_share")
    prev = (0, 0)
    for k in range(1, max(k for k, t, b in low) + 1):
        tot = 3 << (k - 1)

        def wt(v):
            return 2 * high[k, 1, 0][v] + high[k, 2, 0][v]

        live = wt("live")
        pending = wt("large")
        halt = tot - live - pending
        assert halt >= 2 * prev[0] and live >= 2 * prev[1]
        prev = halt, live
        print(k, tot, halt, live, pending, f"{halt / tot:.9f}", f"{live / tot:.9f}")


if __name__ == "__main__":
    audit(int(sys.argv[1]) if len(sys.argv) > 1 else 16)
    census()
