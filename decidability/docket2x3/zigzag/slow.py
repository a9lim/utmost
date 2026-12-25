"""Slowest settling starts of each span (halt or absorption), a few of each.

    python3 slow.py SPEC MAXSPAN [KEEP]

Absorption is "blank left half-tape and the machine about to run left for
ever", detected as: the head has gone 3 cells past the leftmost cell ever
nonzero while reading blanks.  Good enough for a probe.
"""
import sys, itertools, heapq
from sim import parse, blank


def settle(t, q, cells, head, cap=100000):
    tape = dict(enumerate(cells))
    pos = head
    lo = 0
    steps = 0
    while steps < cap:
        s = tape.get(pos, 0)
        a = t[q][s]
        if a is None:
            return "halt", steps + 1
        w, d, p = a
        tape[pos] = w
        pos += 1 if d == "R" else -1
        q = p
        steps += 1
        if pos < lo - 3:
            return "left", steps
    return "cap", steps


def main():
    spec, maxspan = sys.argv[1], int(sys.argv[2])
    keep = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    t = parse(spec)
    for span in range(1, maxspan + 1):
        best = []
        for cells in itertools.product(range(3), repeat=span):
            if cells[0] == 0 and span > 1:
                continue
            for head in range(span):
                if head < span - 1 and cells[-1] == 0:
                    continue
                for q in range(len(t)):
                    fate, steps = settle(t, q, cells, head)
                    item = (steps, fate, chr(65 + q) + ":" + "".join(map(str, cells[:head])) + "[" + str(cells[head]) + "]" + "".join(map(str, cells[head + 1:])))
                    if len(best) < keep:
                        heapq.heappush(best, item)
                    elif item > best[0]:
                        heapq.heapreplace(best, item)
        print(span, sorted(best, reverse=True))


if __name__ == "__main__":
    main()
