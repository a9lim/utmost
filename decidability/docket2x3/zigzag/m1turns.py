"""`---2LB1RB_1LB2RB0RA` as a pointer between two stacks, printed at each turn.

    python3 m1turns.py LEFT MODE RIGHT      e.g.  m1turns.py 1101 '<' 2

The machine in state B is a rewriting system on words with a pointer:
    0 <  ->  < 1        > 1    ->  2 >
    2 <  ->  < 2        > 0    ->  <
    1 <  ->  2 2 >      > 2 1  ->  < 2
                        > 2 2  ->  0 1 >
                        > 2 0  ->  halt
where `u < v` is the tape `u' [y] 1 v` (u = u' y, head on y) and `u > z v`
is the tape `u [z] v`.  One line is printed each time the pointer changes
direction.
"""
import sys


def run(left, mode, right, cap=100000, show=True):
    left = list(left)
    right = list(reversed(right))  # top of the right stack last
    turns = 0
    steps = 0
    def text():
        return "".join(map(str, left)) + (" < " if mode == "<" else " > ") + "".join(map(str, reversed(right)))
    if show:
        print(text())
    while steps < cap:
        steps += 1
        if mode == "<":
            if not any(left):
                return "left", turns
            y = left.pop() if left else 0
            if y == 0:
                right.append(1)
            elif y == 2:
                right.append(2)
            else:
                left += [2, 2]
                mode = ">"
                turns += 1
                if show:
                    print(text())
        else:
            z = right.pop() if right else 0
            if z == 1:
                left.append(2)
            elif z == 0:
                mode = "<"
                turns += 1
                if show:
                    print(text())
            else:
                z2 = right.pop() if right else 0
                if z2 == 0:
                    if show:
                        print(text(), " HALT")
                    return "halt", turns
                if z2 == 1:
                    right.append(2)
                    mode = "<"
                    turns += 1
                    if show:
                        print(text())
                else:
                    left += [0, 1]
    return "cap", turns


if __name__ == "__main__":
    l = [int(c) for c in sys.argv[1]] if sys.argv[1] != "-" else []
    r = [int(c) for c in sys.argv[3]] if len(sys.argv) > 3 and sys.argv[3] != "-" else []
    print(run(l, sys.argv[2], r))
