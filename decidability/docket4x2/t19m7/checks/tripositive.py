"""Read out M7's response by feeding q_+^k(empty) to the pending T19 call."""

from tripending import *
from tritwin import compute, jump
from collections import Counter
import itertools, sys


def pad(k):
    if k == 0:
        return ""
    return ("1" if k % 2 else "2") + "0" * ((k - 1) // 2)


def late(t, x, k):
    if t != "H":
        return t, x + pad(k)
    if not k or k % 2:
        return "hit", ""


def resume(s, k):
    assert k > 0 and k % 2 == 0
    return eat(pad(k), s)


def track(w, cap=100):
    t, x, k = eat(w)
    z = [(t, x, k)]
    while len(z) < cap:
        if late(t, x, k):
            break
        t, x, k = resume(x, k)
        z.append((t, x, k))
    return z


def test(n, m=10):
    c = Counter()
    e = Counter()
    b = {}
    for l in itertools.product("012", repeat=n):
        w = "".join(l)
        if "2" not in w:
            continue
        z = track(w, m)
        pred = late(*z[-1])
        true = compute(w)
        if true is None:
            true = ("hit", "")
        elif isinstance(true, list):
            true = ("loop", true)
        if pred is not None:
            assert true == pred, (w, z, true, pred)
        k = true[0]
        j = len(z)
        c[k, j] += 1
        if k == "loop" and not pred:
            d = z[-2][1]
            v = z[-1][1]
            p = len(d)
            while p > 0 and not v.startswith(d[:p]):
                p -= 1
            r = d[p:], v[p:], z[-1][2]
            e[r] += 1
        b.setdefault((k, j), w)
    print(n, dict(sorted(c.items())), e.most_common(5))
    for k, j in sorted(b):
        if j > 1 and j == max(r for a, r in b if a == k):
            print(k, b[k, j], track(b[k, j], min(m, 10)))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for w in sys.argv[1:]:
            print("input", w, compute(w))
            for z in track(w, 15):
                print(*z, late(*z))
    else:
        for n in range(6, 11):
            test(n)
