"""Finite FIFO instructions selected by their actions on three saved states."""

from lookup import *
from states import Z0, Z1

ops = {
    "01": [],
    "11": [(2, 3), (3, 0), (1, 4)],
    "00": [(2, 3), (3, 1), (2, 3), (1, 4)],
    "10": [(2, 4), (3, 4), (4, 0), (1, 4)],
    "FF": [(4, 0), (3, 0), (1, 4)],
    "F1": [(3, 0), (2, 3), (2, 3), (1, 4)],
    "1F": [(3, 0), (3, 3), (2, 2), (1, 4)],
    "0F": [(3, 2), (4, 0), (2, 3), (1, 4)],
    "F0": [(3, 0), (3, 5), (5, 0), (2, 3), (1, 4)],
}


def writer(b):
    return "".join(p(*k) for k in ops[b])


def stored(b):
    return "".join(g(*k) for k in ops[b][::-1])


tags = {"0": Z0[:17], "1": Z1[:21], "F": signal}
term = {"0": failed[len(S) :], "1": blocked[len(S) :]}


def check():
    for s, x in term.items():
        assert rawact("T", x).startswith(tags[s])
        assert rawact(Q, tags[s]).startswith(S + x)
    for b in ops:
        a = writer(b)
        w = stored(b)
        assert rawact(a, S) == S + w
        assert inst(residual("T", w)) == "T" + a
        print(b, len(w), end=" ")
        for s, y in zip("01F", b + "F"):
            v = rawact(a, Z1 if s == "1" else tags[s])
            print(int(v is not None and v.startswith(tags[y])), end="")
        print()


if __name__ == "__main__":
    check()
