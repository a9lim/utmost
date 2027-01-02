"""Cross-check T19 ordinary returns against two physical M7 runs."""

from itertools import product
from collections import Counter
import sys
from iterate import J
from check_common import seed
from check_sister import simulate, jopen

MARK = "111111100001000101"
HEADERS = (seed(1, 0, "1001"), seed(1, 0, "10001"))
NINE = "1011011110111101111000001100011111111000110000110111111000110111101"
T19 = (
    ((1, -1, 0), (0, 1, 1)),
    ((1, -1, 2), (1, 1, 0)),
    ((0, -1, 3), None),
    ((0, 1, 0), (0, -1, 2)),
)


def t19(w, fuel=150000):
    cells = bytearray(map(int, "11100111" + w))
    head = 5
    state = 0
    for i in range(fuel):
        if head == len(cells):
            cells.append(0)
        if head < 0:
            # Beyond the original left tape with no ones left in that direction.
            assert state in (0, 2, 3)
            return False
        t = T19[state][cells[head]]
        if t is None:
            return True
        value, move, state = t
        cells[head] = value
        head += move
    # Long negative cases can be certified by the word calculation.
    return None


def inspect(x, trace=False):
    y = J(x)
    gap = None if y is None else len(y) - len(x) - 2
    inputs = [h + x for h in HEADERS]
    outcomes = [J(w) for w in inputs]
    assert (y is not None) == any(outcomes)
    if trace:
        print("x", x, "J(x)", y, "gap", gap)
    if gap is not None:
        b = (len(y) - len(y.lstrip("1"))) % 2
        assert outcomes[b].startswith(MARK)
        assert len(outcomes[b]) - len(inputs[b]) - 2 == gap
        assert t19(inputs[b])
    for k in range(3 if gap is None else gap + 2):
        r = [simulate(w + "0" * k) for w in inputs]
        target = gap is not None and gap <= k
        assert target == any(t[0] == "halt" for t in r)
        assert target == (jopen(x + "0" * k) is not None)
        assert target == (y is not None and J(x + "0" * k + "1") is not None)
        if target:
            assert r[b][0] == "halt" and len(r[b][2]) == 2
        if trace:
            print(f"k = {k:2}", *(f"{t[0]} @ {t[1]}" for t in r))
    return gap


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for x in sys.argv[1:]:
            inspect(x, True)
    else:
        results = Counter(
            inspect("".join(bits)) for n in range(12) for bits in product("01", repeat=n)
        )
        print(sum(results.values()), "inputs", dict(results))
        assert inspect(NINE, True) == 9
