"""`---2LB1RB_1LB2RB0RA` as a recursion on frames.

A frame is what lies to the right of one 1 of the left half-tape: a word `a`
over {0,2} left of the pointer and a word `w` right of it.  E(a, w) is the
right word when the pointer comes back to that 1 (a' is a with 0 -> 1):

    E(a, e)      = a'            (a blank is used up)
    E(a, 0 w)    = a' w
    E(a, 1 w)    = E(a 2, w)
    E(a, 2 1 w)  = a' 2 w
    E(a, 2 0 w)  = E(a, 2) = halt
    E(a, 2 2 w)  = E(a 0 2 2, E(e, w))

    python3 m1frames.py N     largest number of calls over w in {1,2}^n, n <= N
"""
import sys, itertools
sys.setrecursionlimit(100000)


class Halt(Exception):
    pass


def E(a, w, count):
    """a: tuple over {0,2}; w: tuple.  Iterative in a, recursive in frames."""
    a = list(a)
    w = list(w)
    i = 0
    while True:
        count[0] += 1
        if i == len(w):
            return tuple(1 if x == 0 else x for x in a)
        x = w[i]
        if x == 0:
            return tuple(1 if y == 0 else y for y in a) + tuple(w[i + 1:])
        if x == 1:
            a.append(2); i += 1
            continue
        y = w[i + 1] if i + 1 < len(w) else 0
        if y == 0:
            raise Halt()
        if y == 1:
            return tuple(1 if z == 0 else z for z in a) + (2,) + tuple(w[i + 2:])
        inner = E((), w[i + 2:], count)
        a += [0, 2, 2]
        w = list(inner); i = 0


if __name__ == "__main__":
    N = int(sys.argv[1])
    for n in range(1, N + 1):
        best = (0, None, None); halts = 0; total = 0
        for w in itertools.product((1, 2), repeat=n):
            c = [0]; total += 1
            try:
                out = E((), w, c)
                if c[0] > best[0]:
                    best = (c[0], w, out)
            except Halt:
                halts += 1
                if c[0] > best[0]:
                    best = (c[0], w, "halt")
        s = lambda t: t if isinstance(t, str) else "".join(map(str, t))
        print(n, "halting", halts, "of", total, " most calls", best[0], s(best[1]), "->", s(best[2]))
