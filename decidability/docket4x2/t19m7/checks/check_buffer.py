"""Compare arbitrary signed trit configurations, unary padding and P."""

from collections import Counter
from itertools import product

from tritwin import compute, jump
from check_joint import TEN, word
from check_common import LONG
from check_sister import jopen
from tripending import eat
from tricontrol import encode


def pad(n):
    return "02"[n % 2] + "1" * (n // 2)


def tail(n):
    assert n >= 0
    return "12"[n % 2] + "0" * (n // 2)


def total(tag, x, s):
    return 2 * len(x) + x.count("2") + len(s) + (tag != "D")


def run(tag, x, s, plus, cap=30000):
    """Return (tag, data or pending bits, nonnegative change), or None on a pump."""
    start = total(tag, x, s)
    calls = {}
    pending = []
    for _ in range(cap):
        if tag == "H" and not x or tag != "H" and not s:
            d = total(tag, x, s) - start
            assert d == 0 or (d > 0) == plus
            return tag, s if tag == "H" else x, abs(d)
        if tag == "H":
            if plus:
                if x in calls:
                    old, index = calls[x]
                    if s.endswith(old) and min(pending[index:]) >= len(old):
                        return None
                calls[x] = s, len(pending)
                pending.append(len(s))
            if x[0] == "2":
                tag, x = "D", "2" + jump(x[1:], plus)
            else:
                x, s = x[1:], x[0] + "0" + s
        elif s[0] == "1":
            tag, x = ("N", x) if tag == "D" else ("D", "0" + x)
            s = s[1:]
        else:
            if tag == "D":
                x, s = jump(x, plus), s[1:]
            else:
                tag, s = "H", "1" + s[1:]
        if plus:
            pending.append(len(s))
    raise RuntimeError("step cap")


def load(f, n):
    t, x, s = f
    return run(t, x + pad(n), s, False)


def emit(result):
    t, v, d = result
    return "1" * d + "00" + v if t == "H" else None


def deep(result):
    t, _, d = result
    return t == "H" and d % 2 == 1 and d >= 3


def meaning(result):
    if result is None:
        return "loop"
    return "hit" if result[0] == "H" else result[:2]


def via_record(result, shift):
    t, v, d = result
    if t != "H":
        if d < shift:
            assert v.endswith("0")
            return t, v[:-1]
        return t, v + (tail(d - shift - 1) if d > shift else "")
    if d <= shift or (d - shift) % 2:
        return "hit"
    return meaning(run("N", "", "1" * (d - shift - 1) + "00" + v, True))


def test(f, counts, depth=6):
    t, x, s = f
    r = run(*f, False)
    b = run(*f, True)
    y = meaning(b)
    if t == "H" and not s:
        a, v, d = eat(x)
        assert r == (a, encode(v, 0)[2:-1] if a == "H" else v, d), (f, r)
        a = compute(x)
        assert y == ("loop" if isinstance(a, list) else a or "hit")
    if t == "N" and not x:
        a = word(s, True)
        assert y == (a[0] if a[0] in ("hit", "loop") else a)
        assert emit(r) == jopen(s)
        assert emit(load(f, 0)) == jopen("11" + s)
    assert via_record(r, 0) == via_record(load(f, 0), 1) == y
    counts["configurations"] += 1
    counts["pumps" if not b else b[0]] += 1
    if b:
        tag, v, d = b
        counts["max_cost"] = max(counts["max_cost"], d)
        expected = (tag, "00" + v if tag == "H" else v + "0", 0)
        assert load(f, d) == expected, (f, b, load(f, d))
    passed = True
    z = None
    for n in range(max(depth, b[2] + 2 if b else 2 * depth)):
        g = load(f, n)
        counts["padded"] += 1
        if not b or n < b[2]:
            assert g[2] > 0
        if not b:
            assert g[0] == "H" and g[2] % 2
        if n % 2 == 0:
            if n:
                assert emit(g) == (jopen(z) if z else None)
            z = emit(g)
            passed = passed and deep(g)
            assert passed == (not b or b[2] > n + 2), (f, b, n, g)
        if g[0] == "H" and g[2] > 0:
            site = ("H", tail(g[2] - 1), g[1])
            # This record is for a padded state whose own right edge is tested again.
            a = (t, x + pad(n), s)
            h = run(*site, False)
            assert load(a, 0) == (*h[:2], h[2] + 1)
            assert load(a, 2) == load(site, 1)
            counts["transfers"] += 1


def main():
    c = Counter()
    for i in range(9):
        for digits in product("012", repeat=i):
            test(("H", "".join(digits), ""), c)
    for i in range(1, 1 << 14):
        test(("N", "", bin(i)[3:]), c)
    for i in range(4):
        for digits in product("012", repeat=i):
            for t in "HDN":
                for j in range(1, 32):
                    test((t, "".join(digits), bin(j)[3:]), c)
    for x in [TEN, "110102", "01020", "02100", "1122011210020111202001212122"]:
        test(("H", x, ""), c, 24)
    test(("N", "", LONG), c, 24)
    for j in range(20):
        test(("H", "1" + "0" * j + "10102", ""), c, 12)
    print(dict(c))
    for f in [("H", "110102", ""), ("N", "", "1000010001010"), ("N", "", LONG)]:
        print(f, "positive", run(*f, True), "negative on x01^k", [load(f, 2 * k) for k in range(4)])


if __name__ == "__main__":
    main()
