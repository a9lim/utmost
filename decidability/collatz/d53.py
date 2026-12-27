"""(5, 3): binary of m = n - 1, no leading zeros, head works at the low end.
Erase a trailing 1 (halving); erase a trailing 0 and triple with carry 1;
the empty number is the halt."""
from check import check
from sim import parse, trace

# 0 blank, 1 2 the binary digits 0 1
# A erase, B C D carries 0 1 2 (moving left), E walk right
SPEC = "---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE"


def start(n):
    bits = [int(c) + 1 for c in bin(n - 1)[2:]] if n > 1 else []
    return (bits or [0]), max(len(bits) - 1, 0), 0


def decode(q, t, p):
    if q != 0:
        return None
    nz = [i for i, s in enumerate(t) if s]
    if not nz:
        return 1
    if p != nz[-1]:
        return None
    seg = t[nz[0]:nz[-1] + 1]
    if 0 in seg or seg[0] != 2:
        return None
    m = 0
    for s in seg:
        m = 2 * m + s - 1
    return m + 1


if __name__ == "__main__":
    trace(parse(SPEC), *start(3), fuel=60)
    check(SPEC, start, decode, {1}, range(1, 2001), halt_entry=(0, 0))
