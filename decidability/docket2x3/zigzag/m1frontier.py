"""`---2LB1RB_1LB2RB0RA`: the map from one frontier configuration to the next.

A frontier configuration is B on a blank with a blank right half-tape, `X >`
in the notation of m1turns.py.  `nxt(X)` runs the pointer system from `X >`
and returns the left word at the next frontier configuration, or 'halt' or
'left'.

    python3 m1frontier.py N        longest chains of frontier visits, |X| <= N
    python3 m1frontier.py X        the chain from X (digits)
"""
import sys, itertools


def nxt(X, cap=10**6):
    left = list(X)
    right = []          # top of stack last
    mode = "<"          # the blank has just been taken: X > e  ->  X <
    for _ in range(cap):
        if mode == "<":
            if 1 not in left:
                return "left"
            y = left.pop()
            if y == 0:
                right.append(1)
            elif y == 2:
                right.append(2)
            else:
                left += [2, 2]
                mode = ">"
        else:
            if not right:
                return tuple(left)
            z = right.pop()
            if z == 1:
                left.append(2)
            elif z == 0:
                mode = "<"
            else:
                if not right:
                    return "halt"
                z2 = right.pop()
                if z2 == 0:
                    return "halt"
                if z2 == 1:
                    right.append(2)
                    mode = "<"
                else:
                    left += [0, 1]
    return "cap"


def chain(X):
    out = [tuple(X)]
    while True:
        Y = nxt(out[-1])
        if isinstance(Y, str):
            return out, Y
        out.append(Y)


if __name__ == "__main__":
    arg = sys.argv[1]
    s = lambda t: "".join(map(str, t))
    if len(arg) > 2 or not arg.isdigit() or set(arg) <= set("012") and len(arg) > 2:
        c, end = chain([int(ch) for ch in arg])
        for x in c:
            print(s(x))
        print(end)
    else:
        for n in range(1, int(arg) + 1):
            best = (0, None, None)
            for X in itertools.product(range(3), repeat=n):
                if X[0] == 0:
                    continue
                c, end = chain(X)
                if len(c) > best[0]:
                    best = (len(c), X, end)
            print(n, "longest chain", best[0], s(best[1]), best[2], flush=True)
