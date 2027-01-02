"""M7's C excursions. All tapes in physical M7 coordinates, L nearest first."""

from check_sister import TABLE, flip
from strip7 import excursion
from sister import step7
from itertools import product


def fibonacci(n):
    a, b = "d", "dc"
    for _ in range(n):
        a, b = b, b + a
    return a


def value(w):
    a, b, s = 1, 2, 0
    for bit in w:
        if bit == "1":
            s += a
        a, b = b, a + b
    return s


def predicted(w, q):
    if q == "c" and w.startswith("1"):
        return "0" + w[1:]
    k = 1 + (q == "c")
    if not w.startswith("0" * k):
        return
    v = step7(w[k:])
    if v is not None:
        y = "0" * (k - 1) + v
        if y.startswith("00"):
            return y


def respond(w, q):
    a = bytearray(map(int, w))
    i = 0
    s = "abcd".index(q)
    for k in range(50000):
        if i < 0:
            return "".join(map(str, a)) if s == 2 else None
        if i == len(a) or TABLE[s][a[i]] is None:
            return
        a[i], d, s = TABLE[s][a[i]]
        i += d
    raise RuntimeError("response exceeded fuel")


def physical(w):
    tape = bytearray(map(int, "0" * 32 + w))
    h = 31
    q = 2
    trace = ""
    for i in range(50000):
        t = TABLE[q][tape[h]]
        if t is None:
            return trace, i + 1
        tape[h], d, q = t
        h += d
        assert 0 <= h < len(tape)
        if h == 32 and d == 1:
            trace += "abcd"[q]
        if h == 31 and d == -1 and q != 2:
            assert q == 0 and tape[27:32] == bytearray([1, 0, 1, 0, 1])
            assert i + 1 == start_last
        if h == 32 and d == 1 and len(trace) == 12:
            start_last = i + 1 + 5
    raise RuntimeError("physical exceeded fuel")


def main():
    word = ""
    f = fibonacci(16)
    for i, t in enumerate(f):
        q, n, d, y = excursion(word, q=2)
        assert q == t and value(y) == i + 1
        assert n == 1 + 2 * (len(word) - len(word.lstrip("1")))
        word = y
        assert "00" not in y and y.endswith("1")
        for k in range(16):
            if i + 2 == len(fibonacci(k + 1)):
                assert word == ("10" * (k + 1))[k % 2 : k % 2 + k + 1]
                outcome, time, _, _ = excursion(word, q=k % 2)
                assert outcome == "halt" and time == k + 3
    print(len(f), "successive C excursions checked")
    count = 0
    for n in range(15):
        for bits in product("01", repeat=n):
            w = "".join(bits)
            for q in "cd":
                assert respond(w, q) == predicted(w, q), (q, w)
                count += 1
    print(count, "right-hand responses checked")
    w = flip("100100110001110000000001000")
    trace, steps = physical(w)
    assert trace == f[:12]
    print("M7 in C on [0]" + w, "replies", trace.upper(), "halt at", steps)


if __name__ == "__main__":
    main()
