"""Checks of the hand analyses of the two (3, 2) docket machines, by running
them from every start configuration up to a span.

usage: rounds.py [MAXSPAN]

The statements are those of ../targets/3x2.md, "The machines with nothing".
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docket2x3"))
from tm import Run, parse  # noqa: E402

SWEEP = "---0LB_1LA1RC_0RC1RB"
ZIGZAG = "---1LB_1RC0LA_1LA1RB"


def starts(m, span):
    for cells in itertools.product(range(2), repeat=span):
        for head in range(span):
            if (head > 0 and cells[0] == 0) or (head < span - 1 and cells[-1] == 0):
                continue
            for q in range(m):
                yield q, list(cells), head


def near(r, k):
    """The `k` cells right of the head, nearest first."""
    return [r.right[-1 - i] if i < len(r.right) else 0 for i in range(k)]


def support(cells):
    """`cells` (far end first) without the blanks at the far end."""
    i = 0
    while i < len(cells) and cells[i] == 0:
        i += 1
    return cells[i:]


def sweep(max_span):
    """`---0LB_1LA1RC_0RC1RB`: once B has `0 1 0` to its right the head stays
    within three cells of where it has been, and the machine halts within
    seven steps for each cell of the left half-tape's support and two more.
    A run that never gets there and does not halt ends in C running right
    over blanks."""
    t = parse(SWEEP)
    worst = 0
    for span in range(1, max_span + 1):
        for q, cells, head in starts(3, span):
            r = Run(t, q, cells, head)
            cap = 16 * span + 16
            entered = None
            while r.steps < cap and r.step():
                if entered is None and r.q == 1 and near(r, 3) == [0, 1, 0]:
                    entered = (r.steps, r.pos, len(support(r.left)) + 1)
                    reach = r.pos
                if entered is not None:
                    reach = min(reach, r.pos)
                    assert r.pos <= reach + 3, (q, cells, head)
            if entered is not None:
                assert r.halted and r.steps - entered[0] <= 7 * entered[2] + 2, (q, cells, head)
                worst = max(worst, r.steps - entered[0] - 7 * entered[2])
            elif not r.halted:
                # C on a blank with nothing but blanks to the right.
                assert r.q == 2 and r.s == 0 and not any(r.right), (q, cells, head)
    print(f"{SWEEP}: checked to span {max_span}; steps after B meets 010, less 7 a left cell: at most {worst}")


def zigzag(max_span):
    """`---1LB_1RC0LA_1LA1RB`: the number of 0s of the left half-tape that
    have a 1 to their left never rises, and B comes from the right onto a 0
    with a blank left half-tape at most twice in a run."""
    t = parse(ZIGZAG)
    most = 0
    for span in range(1, max_span + 1):
        for q, cells, head in starts(3, span):
            r = Run(t, q, cells, head)
            z = support(r.left).count(0)
            blank_turns = 0
            while r.steps < 100000:
                before = r.pos
                if not r.step():
                    break
                now = support(r.left).count(0)
                assert now <= z, (q, cells, head)
                z = now
                if r.q == 1 and r.s == 0 and r.pos < before and not any(r.left):
                    blank_turns += 1
            assert r.halted, (q, cells, head)
            assert blank_turns <= 2, (q, cells, head)
            most = max(most, blank_turns)
    print(f"{ZIGZAG}: checked to span {max_span}; turns on a blank at the left end in one run: at most {most}")


if __name__ == "__main__":
    max_span = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    sweep(max_span)
    zigzag(max_span)
