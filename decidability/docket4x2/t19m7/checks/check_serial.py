"""One three-bit reader reused within P.

python3 check_serial.py
python3 check_serial.py 3 10011 001
"""

from itertools import product
import sys
from check_sister import simulate, predict, flip
from check_counter import physical

V = "100000010100000010011101"
R = "110"
S = "111100001000100010"
G = ("10000101001000100010", "1000010111001000100010")
D = ("1001", "111001")


def encode(code, bits):
    return "".join(code[int(i)] for i in bits)


def words(n, bits, suffix=""):
    assert n >= 0 and bits
    initial = V * n + encode(G, bits) + R + suffix
    old = "00" * n + bits
    left, done = old[: -n - 1], old[-n - 1 :]
    body = encode(G, left) + R + encode(D, done) + suffix
    return [initial, S[1:] + body, S[2:] + "11" + body]


def duration(n, bits):
    one = sum(
        320 * min(n + 1, j) + 272 * (j <= n) for j, b in enumerate(reversed(bits)) if b == "1"
    )
    return 291 + 616 * len(bits) * (n + 1) + 960 * n + 308 * n * (n - 1) + one


def check(n, bits, suffix="", show=False):
    planned = words(n, bits, suffix)
    w = planned[0]
    assert predict(w) == ("halt", planned)
    duration7 = duration(n, bits)
    actual, steps, sites = simulate(w, fuel=duration7 + 10)
    assert actual == "halt" and [s for _, s in sites] == planned
    assert duration7 == steps, (n, bits, steps, duration7)
    assert physical("T", w, fuel=duration7) == ("halt", steps - 292)
    if show:
        print("T19 in A on", "1110[1]11" + w, "halts at", steps - 292)
        print("M7 in A on", "1[1]" + flip(w))
        for t, y in sites:
            print("step", t, "program", y)
        print("halts at", steps)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    if len(sys.argv) > 1:
        check(int(sys.argv[1]), sys.argv[2], *sys.argv[3:], show=True)
    else:
        count = 0
        for size in range(1, 5):
            for ds in product("01", repeat=size):
                for n in range(size + 2):
                    check(n, "".join(ds), ("", "0", "11", "101001")[count % 4])
                    count += 1
        for n, bits in ((0, "10" * 18), (5, "1101001" * 2), (16, "01101010" * 2), (24, "10")):
            check(n, bits, "1100")
            count += 1
        print("Compared", count, "inputs on both machines")
