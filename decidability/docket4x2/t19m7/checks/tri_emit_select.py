"""Generate the constant words in TriSelect from the small-step trace."""

from trirecycle import *
from tri_engine import bits, dat


def terminal(x, w):
    return en.at("H", S + en.carry(x, False), w, lambda n, t, y, z: (t, y) == ("H", ""))


def info():
    first = "1000001111000011011001100001111011001101"
    second = back1(first)
    x = effect(first, ("N", ""))[1][4:]
    y = effect(second, ("N", ""))[1][4:]
    z = en.last("H", S + en.carry(y, False), rec("1", 2))[2][4:]
    return [first, second, *(terminal(w, p)[3] for w, p in [(x, ""), (y, rec("0", 2)), (z, "")])], [
        x,
        y,
        z,
    ]


def emit():
    heads, data = info()
    for name, q in zip(("first", "second", "token", "stopBits", "driftBits"), heads):
        print("def " + name + " : Word := " + bits(q))
    for name, q in zip(("root", "choice", "again"), data):
        print("def " + name + " : W := tr " + dat(q) + " W.e")


if __name__ == "__main__":
    emit()
