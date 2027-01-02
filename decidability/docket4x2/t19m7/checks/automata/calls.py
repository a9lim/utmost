"""Generate and validate T19 recursive edges, in an order useful for pruning."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pattern_obstruction import H, leading


def edges(v, gaps=(0,)):
    if not leading(v) % 2 or "1" not in v[1:] or v == "111001":
        return
    a = H(v)
    for k in gaps:
        w = "1" + "0" * k + "1" + v
        if w == "111001":
            continue
        if a and leading(a[1:]) % 2 and a[1:] != "111001":
            yield w, a[1:]
        yield w, v


def valid(w, x):
    if "1" not in w[1:]:
        return False
    i = w.index("1", 1)
    return (w, x) in edges(w[i + 1 :], (i - 1,))


def sample():
    s = set()
    for i in range(2, 15):
        for bits in product("01", repeat=i - 2):
            s.update(edges("1" + "".join(bits) + "1", (0, 1, 2)))
    root = Path(__file__).resolve().parents[1]
    for pattern in ["pattern_*.tsv", "run_*.tsv"]:
        for p in root.glob(pattern):
            for line in p.read_text().splitlines():
                _, w, x = line.split()
                if w.endswith("1") and x.endswith("1") and valid(w, x):
                    s.add((w, x))

    def order(pair):
        w, x = pair
        v = w[w.index("1", 1) + 1 :]
        if x != v and w.startswith("11"):
            return (0 if len(w) <= 20 else 2, len(w), w, x)
        return (1 if len(w) <= 11 else 3, len(w), w, x)

    return sorted(s, key=order)


if __name__ == "__main__":
    for w, x in sample():
        assert valid(w, x)
        print(w, x)
