"""Look up a bit on T19. The index is zero-based, with missing entries false.

python3 check_lookup.py 1101001 3 --tape
"""

from itertools import product
import sys

from lookup import end, U, R, rawact, physical, J, compile_bits, query, wire, stream, block


def packed(bits, n, suffix=""):
    p = compile_bits(bits)
    assert p.endswith("T0")
    return "1" + wire("0" + p[:-2]) + "01" + "101101000011100" + U * (4 * n) + end + suffix


def tape(bits, n, suffix=""):
    left = "111" + stream(wire(compile_bits(bits)))[::-1]
    right = "11" + query(n) + suffix
    assert len(left) == 86 + 372 * len(bits)
    assert len(right) == 43 + 64 * n + len(suffix)
    return left + right, len(left) - 1


def trial(bits, n, suffix="", verbose=False):
    a = n < len(bits) and bits[n] == "1"
    p = compile_bits(bits)
    v = query(n) + suffix
    out = physical(p, v)
    assert out[0] == ("halt" if a else "left"), (bits, n, out)
    if verbose:
        print("T19 reached", out[0], "after", out[1], "steps")
    y = J(packed(bits, n, suffix))
    assert y is not None and y.startswith(R[4] if a else R[0]), (bits, n, a)
    if verbose:
        print("J returned", y[:18] + "…", "with fifth bit", y[4])
    J.cache_clear()
    return int(a)


def check():
    rows = [stream(wire(block(b))) for b in "01"]
    a, b = rows
    assert len(a) == len(b) == 372
    loc = [i for i in range(len(a)) if a[i] != b[i]]
    assert loc == [82, 87, 88, 89, 91]
    print("Block width", len(a), "differing offsets from the head", loc)
    count = 0
    for i in range(4):
        for v in product("01", repeat=i):
            s = "".join(v)
            for n in range(i + 1):
                trial(s, n)
                count += 1
    print("Raw transition and J checks", count)
    for s in ["1101001", "10000", "0101100", "01101101000"]:
        p = compile_bits(s)
        got = ""
        for n in range(len(s) + 3):
            y = rawact(p, query(n))
            assert y and (y.startswith(R[4]) or y.startswith(R[0]))
            got += "1" if y.startswith(R[4]) else "0"
        assert got == s + "000"
        print("Script check", s, "gave", got)
    for s, n in [("1101001", 0), ("1101001", 2), ("00111", 3), ("001", 4)]:
        trial(s, n, "1110100001100011")
    print("Four more raw and J checks with a suffix")


def main(args):
    if not args:
        return check()
    if (
        len(args) < 2
        or args[2:] not in ([], ["--tape"])
        or set(args[0]) - set("01")
        or not args[1].isdecimal()
    ):
        raise SystemExit(__doc__)
    bits, n = args[0], int(args[1])
    v = bits[n] if n < len(bits) else "0 (out of range)"
    print("Table", bits or "ε", "index", n, "bit", v)
    print(
        "T19 in A on",
        129 + 372 * len(bits) + 64 * n,
        "bits. J input has",
        122 + 372 * len(bits) + 64 * n,
        "bits.",
    )
    if "--tape" in args:
        w, i = tape(bits, n)
        print("T19", w[:i] + "[" + w[i] + "]" + w[i + 1 :])
        print("J  ", packed(bits, n))
    try:
        trial(bits, n, verbose=True)
    except RuntimeError as err:
        print("Independent simulation limit reached", err)


if __name__ == "__main__":
    main(sys.argv[1:])
