"""`1LB0RB---_2LA1LB1RA`: tests for its known non-halting families."""
import sys
from classify import survey

SPEC = "1LB0RB---_2LA1LB1RA"
PATTERN = [1, 0, 1, 0, 0, 1, 0, 1]


def blank(side):
    return all(c == 0 for c in side)


def test(q, left, s, right):
    # left escape: on a blank with nothing to the left, either state
    if s == 0 and blank(left):
        return "left"
    # right cycler: ... 1 0 1 0 0 1 0 1 A:[0] with nothing to the right
    if q == 0 and s == 0 and blank(right) and left[-8:] == PATTERN:
        return "right"
    return None


if __name__ == "__main__":
    span = int(sys.argv[1])
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    survey(SPEC, span, cap, test, int(sys.argv[3]) if len(sys.argv) > 3 else 40)
