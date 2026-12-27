"""(3, 7): ternary of m = n - 1 behind a wall; A is both the walk back
(unpriming) and the state at the leading digit; a leading 1 becomes wall."""
from check import check, tern
from sim import parse, trace

# 0 blank, 1 wall, 2 3 4 digits 0 1 2, 5 6 primed digits 1 2
SPEC = "---1RA2LA1RC5RB3LA4LA_3LA---2RB2RC5RB------_0LA---5RC6RB6RC------"


def start(n):
    return [1] + [d + 2 for d in tern(n - 1)], 0, 0


def decode(q, t, p):
    if q != 0 or t[p] != 1:
        return None
    nz = [i for i, s in enumerate(t) if s]
    seg = t[p + 1:nz[-1] + 1]
    if any(s not in (2, 3, 4) for s in seg) or any(s != 1 for s in t[nz[0]:p]):
        return None
    if seg and seg[0] == 2:
        return None
    m = 0
    for s in seg:
        m = 3 * m + s - 2
    return m + 1


if __name__ == "__main__":
    trace(parse(SPEC), *start(4), fuel=60)
    check(SPEC, start, decode, {1}, range(1, 2001), halt_entry=(0, 0))
