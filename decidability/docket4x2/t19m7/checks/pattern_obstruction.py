"""Check an obstruction to T19 rankings by counts of contiguous bit patterns.

Run python3 pattern_obstruction.py in this directory. The supplied positive
integer multiplicities need no LP package to check. Each row is an actual
second recursive call from H(11v) to H(tail(H(v))). We check the inputs and
outputs separately with overlaps. Full certificates cover unpadded words and
distinct end markers. Padded certificates are for a zero background only.
"""

from collections import Counter
from functools import lru_cache
from itertools import groupby
from pathlib import Path
import sys


def leading(w):
    return len(w) - len(w.lstrip("1"))


@lru_cache(None)
def H(w):
    """T19, with the two stops represented by None."""
    n = leading(w)
    if n % 2 == 0:
        return "11" + "0" * n + "1" + w[n + 1 :]
    if w == "111001" or "1" not in w[1:]:
        return None
    k = w.index("1", 1) - 1
    v = w[k + 2 :]
    r = leading(v)
    if r % 2 == 0:
        return "1" * (k + 2) + "0" * (r + 2) + "1" + v[r + 1 :]
    u = H(v)
    if u is None:
        return None
    y = H(u[1:])
    return None if y is None else "1" * (k + 1) + y


def second(w):
    assert w.startswith("11") and w != "111001"
    assert leading(w) % 2 == 1
    z = H(w[2:])
    assert z is not None and z[0] == "1"
    return z[1:]


def runs(w):
    return Counter((c, len(list(g))) for c, g in groupby(w))


def check(rows, k, left="", right=""):
    diff = Counter()
    for c, w, x in rows:
        assert c > 0 and not (set(w + x) - set("01"))
        assert x == second(w)
        assert leading(x) % 2 == 1 and x != "111001" and "1" in x[1:]
        for d, v in [(c, w), (-c, x)]:
            v = left + v + right
            for i in range(len(v)):
                for j in range(i + 1, min(i + k, len(v)) + 1):
                    diff[v[i:j]] += d
    assert not any(diff.values()), [(s, d) for s, d in diff.items() if d]


def main():
    if not __debug__:
        sys.exit("Run this checker without -O.")
    a = "1111100001011010001"
    b = second(a)
    c = second(b)
    assert runs(a) == runs(c)
    check([(1, a, b), (1, b, c)], 6, "00000", "00000")
    print("Two successive calls preserve the full run histogram in aggregate")
    print(a, b, c, sep=" -> ")
    root = Path(__file__).parent
    for file in sorted(root.glob("pattern_padded*.tsv")):
        k = int(file.stem.removeprefix("pattern_padded"))
        rows = [
            (int(m), w, x) for m, w, x in (line.split() for line in file.read_text().splitlines())
        ]
        check(rows, k, "0" * (k - 1), "0" * (k - 1))
        print(f"Verified lengths 1..{k} with zero padding on {len(rows)} second calls")
    for file in sorted(root.glob("pattern_full*.tsv")):
        k = int(file.stem.removeprefix("pattern_full"))
        rows = [
            (int(m), w, x) for m, w, x in (line.split() for line in file.read_text().splitlines())
        ]
        check(rows, k)
        check(rows, k, "<" * (k - 1), ">" * (k - 1))
        check(rows, k, "0" * (k - 1), "0" * (k - 1))
        print(
            f"Verified lengths 1..{k} on {len(rows)} second calls, "
            f"total multiplicity {sum(r[0] for r in rows)}"
        )


if __name__ == "__main__":
    main()
