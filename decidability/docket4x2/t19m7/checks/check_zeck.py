"""Cross-check Fibonacci truncation and the two reflected tests against the scalar recursions."""

from collections import Counter
from itertools import product

from fibscalar import scalar
from negfib import advance, f, z


def fall(n):
    if n < 2:
        return 0
    return 1 if n == 2 else f(n)


def check(last=20):
    fib = [1, 1]
    while len(fib) <= last + 8:
        fib.append(sum(fib[-2:]))
    scripts = ["".join(w) for j in range(5) for w in product("01", repeat=j)]
    counts = Counter()
    for k in range(3, last + 1):
        b = fib[k]
        assert z(b) + k % 2 == fib[k + 1]
        assert fall(b - 1) == (b - 2 if k % 2 else 0)
        for u in range(1, fib[k + 1]):
            assert z(b + u) == fib[k + 1] + z(u)
            if u < b:
                assert z(u) + z(b - u) + 1 == fib[k + 1]
        for x in range(b + 1):
            y = b + x
            assert fall(x) == max(0, fall(y) - b)
            if x == 2:
                continue
            assert x - fall(x) == min(x, y - fall(y))
            for w in scripts if k <= 13 else ["0" * 8]:
                assert advance(w, x) == max(0, advance(w, y) - fib[k + len(w)])
                counts["scripts"] += 1
    for m in range(1, fib[last] + 1):
        r = scalar(m)
        assert r != "limit", m
        positive = isinstance(r, int) and r > 0
        counts["return" if positive else "halt" if r is None else "cycle"] += 1
        for k in range(last + 1):
            a = fall(max(0, fib[k] - m))
            c = fall(max(0, fib[k + 1] - m))
            assert (a > 0 and c > 0) == (positive and r < fib[k])
            if positive:
                assert a == max(0, fib[k] - r)
            counts["pairs"] += 1
    assert scalar(289) == 776 and scalar(2140) == [2140]
    print("Fibonacci indices through", last, "with b_k =", fib[last])
    print(dict(counts))


if __name__ == "__main__":
    check()
