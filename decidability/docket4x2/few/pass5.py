"""#5 1LA0LB_1RC0LA_0RD1RA_1RB--- from B:[0].* (B on a blank, all blank to its left, right word r
nearest first): one pass to the next such configuration. Few lane, 4x2-few.md section 5."""
import itertools, sys
from visits import parse
tm = parse('1LA0LB_1RC0LA_0RD1RA_1RB---')
def onepass(r, steps=50000):
    tape = {1 + i: int(c) for i, c in enumerate(r)}
    q, pos = 1, 0
    for t in range(steps):
        x = tape.get(pos, 0)
        a = tm[q, x]
        if a is None:
            return 'halt', None, None, t
        wr, d, nq = a
        tape[pos] = wr; pos += d; q = nq
        if q == 1 and tape.get(pos, 0) == 0 and not any(v for k, v in tape.items() if k < pos):
            hi = max([k for k, v in tape.items() if v] + [pos])
            return 'ret', ''.join(str(tape.get(k, 0)) for k in range(pos + 1, hi + 1)), pos, t
        if q == 0 and tape.get(pos, 0) == 0 and not any(v for k, v in tape.items() if k < pos):
            return 'closedA', None, None, t
    return 'run', None, None, steps
def gaps(w):
    """w nearest first: list of (run of 0s) lengths before each 1."""
    out, k = [], 0
    for c in w:
        if c == '0': k += 1
        else: out.append(k); k = 0
    return out
if __name__ == '__main__':
    n = int(sys.argv[1])
    for L in range(n + 1):
        for bits in itertools.product('01', repeat=L):
            r = ''.join(bits)
            if r and r[-1] == '0': continue
            o, nr, sh, t = onepass(r)
            print(f"{str(gaps(r)):24s} {o:7s} {'' if nr is None else str(gaps(nr))} {'' if sh is None else sh} {t}")
