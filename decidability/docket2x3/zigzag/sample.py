"""Settling times of random start configurations of a given span.

    python3 sample.py SPEC SPAN COUNT [SEED]

Prints the largest number of steps found and its start, and how the runs
ended.  A probe for how the time grows with the span beyond what an
exhaustive run reaches.
"""
import sys, random
from hank import settle, loops_left
from sim import parse


def main():
    spec, span, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    t = parse(spec)
    best = (0, None)
    total = 0
    for _ in range(count):
        cells = [rng.randrange(3) for _ in range(span)]
        head = rng.randrange(span)
        q = rng.randrange(len(t))
        steps = settle(t, q, cells[:head], cells[head], cells[head + 1:], cap=10**7)
        total += steps
        if steps > best[0]:
            best = (steps, chr(65 + q) + ":" + "".join(map(str, cells[:head])) + "[" + str(cells[head]) + "]" + "".join(map(str, cells[head + 1:])))
    print(f"span {span}: mean {total / count:.1f}, largest {best[0]} from {best[1]}")


if __name__ == "__main__":
    main()
