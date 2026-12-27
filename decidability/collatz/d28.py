"""(2, 8): ternary of m = n - 1 behind a fixed left marker; the right sweep
halves and primes, the left sweep unprimes and its state says whether every
digit so far was zero."""
from check import check, tern
from sim import parse, trace

# 0 blank, 1 marker, 2 3 4 digits 0 1 2, 5 6 7 primed digits 0 1 2
SPEC = "3LA1RA5RA5RB6RA2LA3LA4LA_0LB---6RB7RA7RB2LB3LA4LA"


def start(n):
    return [1] + [d + 2 for d in (tern(n - 1) or [0])], 0, 0


def decode(q, t, p):
    if q != 0 or t[p] != 1:
        return None
    nz = [i for i, s in enumerate(t) if s]
    if p != nz[0]:
        return None
    seg = t[p + 1:nz[-1] + 1]
    if not seg or any(s not in (2, 3, 4) for s in seg):
        return None
    m = 0
    for s in seg:
        m = 3 * m + s - 2
    return m + 1


if __name__ == "__main__":
    trace(parse(SPEC), *start(3), fuel=60)
    check(SPEC, start, decode, {2}, range(1, 2001), halt_entry=(1, 1))
