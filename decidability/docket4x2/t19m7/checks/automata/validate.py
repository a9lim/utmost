"""Validate the finite T19 inputs and count accessible tables independently."""

from calls import valid
from math import comb, factorial
from pathlib import Path
import h


def check(path):
    pairs = [tuple(line.split()) for line in Path(path).read_text().splitlines()]
    assert len(set(pairs)) == len(pairs)
    for w, x in pairs:
        assert valid(w, x) and set(w + x) <= {"0", "1"}
        assert w[0] == x[0] == w[-1] == x[-1] == "1"
        assert h.odd(w) and h.odd(x)
        assert w != "111001" and x != "111001"
        v = w[w.index("1", 1) + 1 :]
        assert h.odd(v) and v != "111001" and "1" in v[1:]
        assert v == x or h.h(v) == "1" + x
    print(path, len(pairs), "verified calls")
    return set(pairs)


def counts(nmax):
    a = [0]
    for n in range(1, nmax + 1):
        a.append(
            n ** (2 * n) - sum(comb(n - 1, j - 1) * a[j] * n ** (2 * (n - j)) for j in range(1, n))
        )
        yield a[n] // factorial(n - 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    h.setp(2)
    assert check("ordered_L.txt") == check("ordered_R.txt")
    for k in (4, 5):
        check(f"lex{k}.txt")
    a = list(counts(8))
    print("reachable by size", a)
    print("total through eight per direction", sum(a))
