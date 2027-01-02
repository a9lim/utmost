"""One self-reproducing reader for three scans on M7."""

from tridouble import *
from trilayers import blockword
import tri_engine as en
import tridouble as db

R3 = "10111111010110010001010101000101100101010"
Y = A(L * 7 + R3)[len(R3) :]
Z = en.word(feed(S, 1, blockword("001001"))[1][:-6])


def rec(d, i):
    l, r = 2 + int(d), 2 - int(d)
    if i == 0:
        return Q * (r - 1) + T + Q + T + Q * l
    if i == 3:
        return L * r + Z + L * (l - 2)
    u = E if i == 1 else F2
    return L * r + u + L * 2 + u + L * l


def recdata(d, i):
    l, r = 2 + int(d), 2 - int(d)
    u = [db.a, db.b, db.c][i]
    return B * l + u + B * 2 + u + B * r


u3 = "00" + "10001010101000000010001010100100010100100010110010100100010"
HEDS = [u0, u1, u2, u3]


def site(ds, i, n=0):
    return HEDS[i] + "".join(rec(d, i) for d in ds) + L * (n + 21 - 7 * i) + R3 + Y * i


if __name__ == "__main__":
    for i in range(3):
        for d in "01":
            r = rec(d, i)
            assert len(r) == 114 and effect(r, ("N", P)) == ("N", P + recdata(d, i), 0)
            print(
                i,
                d,
                "writes",
                en.last("N", P + "#", r)[0],
                "traversed",
                en.at("H", S + en.carry(recdata(d, i) + "#", False), "", en.sel)[0],
                r,
            )
            assert feed(S, 1, recdata(d, i))[0] == "H" and en.word(
                feed(S, 1, recdata(d, i))[1][:-6]
            ) == rec(d, i + 1)
    for ds in ("", "0", "1", "11", "1000", "010001"):
        w = site(ds, 0)
        h, l = predict(w)
        assert [site(ds, i) for i in range(4)] == l and h == "halt"
        print(ds, len(w), h, [n for n, _ in db.simulate(w)[2]], db.simulate(w)[:2])
