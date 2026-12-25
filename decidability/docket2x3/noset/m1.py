"""`---1LA1RB_2RB2LB1RA`: tests for its known non-halting families."""
import sys
from classify import survey

SPEC = "---1LA1RB_2RB2LB1RA"


def blank(side):
    return all(c == 0 for c in side)


def test(q, left, s, right):
    # right escape: B on a blank with nothing to its right
    if q == 1 and s == 0 and blank(right):
        return "right"
    # left cycler, read when B hits the frontier: 0^inf B:[0] 2^a 1 ...
    if q == 1 and s == 0 and blank(left):
        r = right[::-1]
        a = 0
        while a < len(r) and r[a] == 2:
            a += 1
        k = 0
        while a + k < len(r) and r[a + k] == 1:
            k += 1
        if a % 2 == 1 and a >= 3 and k >= 1:
            return "left"
        if a == 2 and k >= 3:
            return "left"
    return None


if __name__ == "__main__":
    span = int(sys.argv[1])
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    survey(SPEC, span, cap, test, int(sys.argv[3]) if len(sys.argv) > 3 else 40)
