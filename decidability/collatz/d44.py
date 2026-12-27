"""(4, 4): ternary of m = n - 1, no leading zeros; leading 1 erased;
empty number is the halt."""
from check import check, tern
from sim import parse, trace

SPEC = "------0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD"


def start(n):
    return [d + 1 for d in tern(n - 1)] or [0], 0, 0


def decode(q, t, p):
    if q != 0:
        return None
    # head on the leftmost nonblank cell, or the tape is blank
    nz = [i for i, s in enumerate(t) if s]
    if not nz:
        return 1
    if p != nz[0]:
        return None
    seg = t[nz[0]:nz[-1] + 1]
    if 0 in seg or seg[0] == 1:
        return None
    m = 0
    for s in seg:
        m = 3 * m + s - 1
    return m + 1


if __name__ == "__main__":
    trace(parse(SPEC), *start(4), fuel=60)
    check(SPEC, start, decode, {1}, range(1, 2001), halt_entry=(0, 0))
