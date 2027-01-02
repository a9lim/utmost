"""Compare the two physical machines and the row transformations.

python3 check_register.py 0 drift 01010
python3 check_register.py
"""

from itertools import product
from collections import Counter
import sys
from check_joint import word
from check_relay import T19
from check_sister import simulate, jopen, flip, predict

MODES = ("halt", "drift", "sweep")
HEAD = {
    "0": (
        "1110011000011000000001100000000011001101",
        "1000011000011000000001100000000011001101",
        "1000000000011000000001100000000011001101",
    ),
    "1": (
        "1000000011111111000001101101111011001101",
        "1000001111111111000001101101111011001101",
        "1000011011011000110001101101111011001101",
    ),
}
WRITER = {"0": "100100101" * 4, "1": "111000000011110111100001100011001101"}
ECHO = {"0": "101111010" * 4, "1": "101111010101101011001000101101111010"}
TAIL = "10010010110010000001000100010011"
END = "1011110101011110101011010011"
TOKEN = {
    "0": (
        "1111000010001000001011110000100010001010010001011110010110010100010101101101111010",
        "1100001000100010000010110000100010001010010001011110010110010100010101101101111010",
        "1100101010001000100000100000100010001010010001011110010110010100010101101101111010",
    ),
    "1": (
        "1111001010001000100000001011001000100010101010000000000000101100100010111101111010",
        "1100001000100000101000000010001000100010101010000000000000101100100010111101111010",
        "1111110000101011000100010101101000100010101010000000000000101100100010111101111010",
    ),
}


def script(d, m, x):
    if not x:
        raise ValueError("A nonempty row is required")
    return HEAD[d][MODES.index(m)] + "".join(WRITER[c] for c in x) + TAIL


def out(d, m, x):
    if x[0] == d:
        return TOKEN[d][MODES.index(m)] + "".join(ECHO[c] for c in x[1:]) + END


def t19(w, fuel=3000000):
    cells = bytearray(map(int, "1110111" + w))
    head = 4
    q = 0
    for i in range(fuel):
        if head < 0:
            assert q in (0, 2, 3)
            return "left", i
        if head == len(cells):
            if q == 0 and cells[-1] == 1:
                return "right", i  # 1[A0] → 01[A0] in three steps
            cells.append(0)
        t = T19[q][cells[head]]
        if t is None:
            return "halt", i + 1
        cells[head], step, q = t
        head += step
    raise RuntimeError("T19 fuel exhausted")


def score(t, x):
    return 2 * len(x) + x.count("2") + int(t == "N")


def small(w):
    from tri_engine import run

    for j, t, x, p in run("N", "", w, True, limit=900000):
        if t == "h":
            return ("hit", j)
        if t == "H" and x.endswith("10102") and x[:-5].rstrip("0") == "1":
            return ("loop", x)
    return t, x


def check(d, m, x, show=False):
    w = script(d, m, x)
    assert len(w) == 72 + 36 * len(x)
    y = jopen(w)
    assert y == out(d, m, x)
    if y:
        for t in ["0", "1011", "1110101100010"]:
            assert jopen(w + t) == y + t
    true = t19(w)
    assert true[0] == ("halt" if x[0] == d else "right"), (true, d, m, x)
    mode, n, r = simulate(w)
    expected = m if x[0] == d else "sweep"
    assert mode == expected, (mode, n, d, m, x)
    jumps = 0 if x[0] != d else {"halt": 2, "drift": 1, "sweep": 4 if d == "0" else 1}[m]
    assert len(r) - 1 == jumps
    assert (mode, [u for _, u in r]) == predict(w)
    if y:
        assert y[1:] == r[1][1]
    result = small(w)
    if len(x) <= 4:
        assert result[0] == word(w, True)[0]
    if mode == "sweep":
        assert result[0] == "D" and score(*result) == len(w) + 2 + jumps
    else:
        assert result[0] == ("hit" if mode == "halt" else "loop")
    if show:
        print("T19", "1110[1]11" + w, true)
        print("M7 ", "1[1]" + flip(w), (mode, n), "restarts", jumps)
        print("P result", y)
    return true[0], mode, jumps


def test(N=4):
    c = Counter()
    for i in range(1, N + 1):
        for d, m, p in product("01", MODES, product("01", repeat=i)):
            c[check(d, m, "".join(p))] += 1
    print(sum(c.values()), "paired runs through", N, "stored bits", dict(c), flush=True)
    for i in (6, 12, 24):
        for d, m in product("01", MODES):
            assert check(d, m, d + "01" * i)[1] == m
    print("18 matched cases with 13, 25 and 49 stored bits")
    c = Counter()
    for i in range(1 << 15):
        p = bin(i + 1)[3:]
        if len(p) > 14:
            break
        mode, log = predict(p)
        if mode != "sweep":
            continue
        u = word(p, True)
        assert score(*u) == len(p) + 1 + int("0" in p) + len(log) - 1, (p, u)
        c[len(log) - 1] += 1
    print("M7 width check for all", sum(c.values()), "sweeps through 14 bits", c)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        check(*sys.argv[1:], show=True)
    else:
        test()
