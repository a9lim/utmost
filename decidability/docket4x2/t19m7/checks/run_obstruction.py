"""T19. Exact integer checks of obstructions to local rankings.

The accompanying TSV files give a positive multiplicity, caller word and
child word per row. All children still have odd initial run and have a
second one. See run_obstruction.md for the argument.
"""

from collections import Counter
from itertools import groupby
from pathlib import Path
import sys

from pattern_obstruction import H, leading, second


def data(label):
    rows = []
    for line in Path(__file__).with_name(f"run_{label}.tsv").read_text().splitlines():
        count, w, x = line.split()
        assert int(count) > 0 and not (set(w + x) - set("01"))
        assert w != "111001" and x != "111001"
        assert leading(w) % 2 and leading(x) % 2 and "1" in x[1:]
        v = w[w.index("1", 1) + 1 :]
        assert leading(v) % 2
        if x != v:
            a = H(v)
            assert a is not None and x == a[1:]
        rows.append((int(count), w, x))
    print(label, len(rows), "recursive calls")
    return rows


def weighted(rows):
    for c, w, x in rows:
        yield -c, w
        yield c, x


def encode(w, d):
    if d is None:
        return tuple(w)

    def tag(n):
        return n if not d or n < d else d + (n - d) % 2

    return tuple((b, tag(len(list(g)))) for b, g in groupby(w))


def check(rows, k, d=None, uniform=False, ends_only=False):
    """d=None for bits, 0 for exact runs, d>0 keeps n<d then parity."""
    interior, ends, counts = Counter(), Counter(), Counter()
    for c, word in weighted(rows):
        v = ("<",) * (k - 1) + encode(word, d) + (">",) * (k - 1)
        for i in range(len(v) - k + 1):
            t = v[i : i + k]
            bag = ends if t[0] == "<" or t[-1] == ">" else interior
            bag[t] += c
        for b in "01":
            counts[b] += c * word.count(b)
    assert not any(ends.values())
    if ends_only:
        return
    if not uniform:
        assert not any(interior.values()) and not any(counts.values())
        return
    assert len(set(interior.values())) == 1
    delta = next(iter(interior.values()))
    assert delta > 0
    if d is None:
        assert len(interior) == 2**k
    else:
        assert d > 0 and len(interior) == 2 * (d + 1) ** k
        for b in "01":
            assert counts[b] == 5000 * delta
        assert sum(range(1, d + 2)) * (d + 1) ** (k - 1) < 5000
    print("  gain per interior pattern", delta, "on", len(interior), "patterns")


def main():
    if not __debug__:
        sys.exit("Run this checker without -O.")
    a = "11100111"
    b = second(a)
    c = second(b)
    assert b == "11100001" and c == "11111001"
    assert encode(a, 1) == encode(c, 1) and Counter(a) == Counter(c)
    check(data("exact4"), 4, 0)
    check(data("short6"), 6, 3)
    check(data("weak_bits10"), 10, uniform=True)
    for k, d in ((5, 1), (4, 2), (3, 4)):
        check(data(f"weak_{k}_{d}"), k, d, uniform=True)
    for file in sorted(Path(__file__).parent.glob("run_mix_*.tsv")):
        _, _, bits, runs = file.stem.split("_")
        rows = data(file.stem[4:])
        check(rows, int(bits))
        check(rows, int(runs), 0)
    for file in sorted(Path(__file__).parent.glob("run_lex_*.tsv")):
        _, _, bits, runs = file.stem.split("_")
        rows = data(file.stem[4:])
        check(rows, int(bits), ends_only=True)
        check(rows, int(runs), 0)
    print("All identities verified.")


if __name__ == "__main__":
    main()
