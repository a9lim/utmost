"""One fixed script per bit, with a unary query on the right."""

from carry import *
from check_counter import physical, wire, stream, J
from itertools import product

entries = [(1, 1), (3, 0), (2, 3), (1, 4), (1, 4)]
A = "T00T00T0T000TT0T0T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TT0TTT0TT000TTT00TT0T0T00T00T0T0TTT00TT0T0"
B = "".join(p(*k) for k in entries)
L = "".join(g(*k) for k in entries[::-1])
assert rawact(A, S) == rawact(B, S) == S + L
assert inst(residual("T", L)) == "T" + B
assert rawact(B, signal).startswith(signal)
assert rawact(A + D, sink).startswith(sink)
assert rawact(D, sink).startswith(sink)
read = "T000T0T000T0T0T0T0"
for w in [blocked, failed]:
    assert rawact(A + D, w).startswith(blocked)
for v, k in [(S, 0), (signal, 0), (sink, 4)]:
    assert rawact(read, v).startswith(R[k])


def strip(z):
    r = []
    while z.startswith(S + GAMMA):
        if z.startswith(S + GAMMA + L):
            z = S + z[len(S + GAMMA + L) :]
            r.append(1)
        else:
            z = S + z[len(S + GAMMA) :]
            r.append(0)
    return r, z


def probe():
    for k in range(7):
        x = rawact(A + D * (k + 1), signal)
        r, z = strip(x)
        print(k, r, z.startswith(blocked), z.startswith(failed), z[:72], len(x))
    for w in [D, A + D]:
        for v in [S, signal, blocked, failed, sink]:
            u = rawact(w, v)
            print(w == D, len(v), len(u) if u else "-", str(u)[:45])


if __name__ == "__main__":
    probe()


def block(b):
    return (B if b == "1" else A) + D * 4


def compile_bits(bits):
    return D + "".join(block(b) for b in bits) + read


def query(i):
    return S + U * (4 * i) + end
