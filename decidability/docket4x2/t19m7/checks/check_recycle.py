"""One reader supplied once, reused on each pass through a binary row.

python3 check_recycle.py
python3 check_recycle.py select 1010
python3 check_recycle.py three 0101
"""

from itertools import product
from collections import Counter
import sys
from check_sister import simulate, predict, flip

HEAD = (
    "1011011000011000110110110001111111111011001101",
    "111001000101010100010001011011110101101010001000101",
    "11111110000100000000010110001000100010110000101001000101",
    "0010001010101000000010001010100100010100100010110010100100010",
)
FIRST = "1000001111000011011001100001111011001101"
SECOND = "111110000101011000100010101101000101001000101"
HALT = "00" + (
    "001010001010100100000100010001011010000100010101001000100010111100101101101011101111010"
    "101111010101111010101111010101111110101101111010101111010101111010101111010"
)
DRIFT = "100" + (
    "001000100010101101011101010001000101110101000101110010101110100010001010100101010100010"
    "001010110101001010010001011101010101001010110001000100010101101011011101111010"
)
Q = "100100101"
U = "101111010"
R = "10111111010110010001010101000101100101010"
Y = "10001010110101100101011101000100010101101000001010010101101"
T = "100101111110100000010100001011010010101"
E = "101111111111110001011001000101"
F = "101111110101101111010101111010"
Z = "001011111111111001011101111101010110101001010010001011101010101001010110001000100010101101011011"
CODE = (
    (Q + T + Q + T + Q * 2, T + Q + T + Q * 3),
    (U * 2 + E + U * 2 + E + U * 2, U + E + U * 2 + E + U * 3),
    (U * 2 + F + U * 2 + F + U * 2, U + F + U * 2 + F + U * 3),
    (U * 2 + Z, U + Z + U),
)


def row(ds, j):
    return "".join(CODE[j][int(x)] for x in ds)


def body(ds, j, extra=0, suffix=""):
    return row(ds, j) + U * (21 - 7 * j + extra) + R + Y * j + suffix


def expected(kind, ds, extra=0, suffix=""):
    b = lambda j: body(ds, j, extra, suffix)
    if kind == "three":
        return "halt", [h + b(j) for j, h in enumerate(HEAD)]
    if not ds or kind != "select":
        raise ValueError("Use three or select. The select header needs a nonempty row.")
    first = ds[0] == "1"
    end = (DRIFT if first else HALT) + body(ds[1:], 2 + int(first), extra, suffix)
    return ("drift" if first else "halt"), [FIRST + b(0), SECOND + b(1), end]


def check(kind, ds, extra=0, suffix="", show=False):
    mode, words = expected(kind, ds, extra, suffix)
    w = words[0]
    assert len(w) == (276 if kind == "three" else 270) + 114 * len(ds) + 9 * extra + len(suffix)
    assert [len(x) - len(w) for x in words] == list(range(len(words)))
    assert predict(w) == (mode, words)
    true, moves, log = simulate(w, fuel=100000 + 40000 * len(ds) + 3000 * extra)
    assert true == mode and [u for _, u in log] == words
    if kind == "three":
        observed = 40828 + 33972 * len(ds) + 2316 * extra
    elif mode == "halt":
        observed = 58471 + 20384 * (len(ds) - 1) + 1544 * extra
    else:
        observed = 71770 + 33972 * (len(ds) - 1) + 2316 * extra
    assert moves == observed, (kind, ds, extra, suffix, moves, observed)
    if show:
        print("M7 in A on", "1[1]" + flip(w))
        for t, x in log:
            print("Step", t, "program", x)
        print(mode, "after", moves, "steps")
    return kind, true


def tests():
    for a, b in CODE:
        assert len(a) == len(b) == 114 and a != b
    count = Counter()
    for i in range(32):
        ds = bin(i + 1)[3:]
        for kind in ("three", "select") if ds else ("three",):
            count[check(kind, ds, extra=i % 3, suffix=("0", "11", "101001")[i % 3])] += 1
    for ds in ("01101001", "10" * 8, "01001101" * 4, "10110010" * 4):
        for kind in ("three", "select"):
            count[check(kind, ds, 7)] += 1
    print(sum(count.values()), "physical runs and every intermediate restart word", dict(count))


if __name__ == "__main__":
    sys.setrecursionlimit(15000)
    if len(sys.argv) > 1:
        check(*sys.argv[1:3], show=True)
    else:
        tests()
