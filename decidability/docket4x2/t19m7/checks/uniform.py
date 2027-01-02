"""Find a common instruction width for all six-state maps, using just C and D."""

from array import array
from functools import lru_cache
from itertools import product

from check_control import CYCLE, MOVE, R, expand, wire
from formula import stream, execute


def index(f):
    code = 0
    for v in f:
        code = code * 7 + v
    return code


COUNT = 7**6
TARGET = 6**6
START = index(range(6))


@lru_cache(maxsize=1)
def common():
    # C^7 has width 21 and fixes all seven states. For each map and
    # residue mod 21 we only need the first path, then we can pad it.
    arcs = [array("I"), array("I")]
    final = bytearray(COUNT)
    for f in product(range(7), repeat=6):
        final[index(f)] = 6 not in f
        for a, g in zip(arcs, (CYCLE, MOVE)):
            a.append(index(g[i] for i in f))
    unknown = 2**32 - 1
    prev = array("I", [unknown]) * (COUNT * 21)
    prev[START] = 2 * START
    counts = [0] * 21
    pending = [array("I") for _ in range(26)]
    pending[0].append(2 * START)
    width = 0
    while any(pending):
        r = width % 21
        bucket = pending[width % 26]
        for edge in bucket:
            node, label = divmod(edge, 2)
            v = arcs[label][node] if width else START
            key = r * COUNT + v
            if width and prev[key] != unknown:
                continue
            prev[key] = edge
            counts[r] += final[v]
            if counts[r] == TARGET:
                return width, prev
            pending[(width + 3) % 26].append(2 * v)
            pending[(width + 25) % 26].append(2 * v + 1)
        pending[width % 26] = array("I")
        width += 1
    raise RuntimeError("No common width found")


def script(f):
    width, prev = common()
    n = width
    v = index(f)
    rev = []
    while v != START or n % 21:
        v, label = divmod(prev[(n % 21) * COUNT + v], 2)
        rev.append("CD"[label])
        n -= (3, 25)[label]
    assert n >= 0
    return "".join(reversed(rev)) + "C" * (n // 3)


def block(f):
    """Code in execution order from the head outward."""
    return stream(wire(expand(script(f))))


def dfa(start, step0, step1, accept, bits):
    initial = block((start,) * 6)
    letters = [block(step0), block(step1)]
    final = block(tuple(4 if i in accept else 0 for i in range(6)))
    program = initial + "".join(letters[int(b)] for b in bits) + final
    left = "111" + program[::-1] + "00"
    return left + "111" + R[6], len(left)


def check():
    w, _ = common()
    print("least common width over C,D:", w)
    for f in product(range(6), repeat=6):
        p = script(f)
        assert len(wire(expand(p))) == w
        v = tuple(range(6))
        for a in p:
            op = CYCLE if a == "C" else MOVE
            v = tuple(op[i] for i in v)
        assert v == f
    print("checked all", TARGET, "fixed-width instructions")
    for s in ["", "0", "1", "101", "110", "10101", "101111", "00000000000110"]:
        # Accumulate the binary numeral modulo six.
        tape, h = dfa(0, (0, 2, 4, 0, 2, 4), (1, 3, 5, 1, 3, 5), {0}, s)
        y, steps = execute(tape, len(tape) * 2000, h)
        assert y == (int("0" + s, 2) % 6 == 0)
        print(repr(s), "accept" if y else "reject", steps)


if __name__ == "__main__":
    check()
