"""Generate literals for the program assembled by the 24-bit reader."""

from rowcode import *
from tri_engine import bits


def table():
    r4 = rawact("T", c + r2)[len(S) :]
    for name, value in [
        ("reader", r1),
        ("temp", r2),
        ("switch", r3[:-1]),
        ("mid", r4),
        ("da", d1),
        ("db", f),
        ("Qa", "1" + d1[:-1]),
        ("Qb", "1" + f[:-1]),
    ]:
        print("def " + name + " : Word := " + bits(value) + " -- " + value)
    print()
    for name, t in [("Q", Q[1:]), ("callA", acts[0]), ("callB", acts[1]), ("finish", L)]:
        print(
            "def "
            + name
            + " : Word := "
            + bits(t.translate(str.maketrans("T0", "01")))
            + " -- "
            + t
        )
    print()
    for name, array in [
        ("acc", ["1100100010", "100001000100010", "11110000100010", "0000100010"]),
        (
            "post",
            [
                "100001010000001000100010100101001",
                "100101000010001000101011010110010",
                "100000010100100010100100010001011",
                "100101001010001000101011110001000",
            ],
        ),
    ]:
        print("def " + name + " : Fin 4 → Word")
        for i, v in enumerate(array):
            print("  | " + str(i) + " => " + bits(v) + " -- " + v)
        print()


if __name__ == "__main__":
    table()
