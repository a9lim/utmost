"""Turn positions for any member, by simulation on a fixed left end: every A1 -> 0LB followed by
B1 -> 0RD is a turn at the pair (c-1, c), which changes cell c-1 from 1 to 0 and leaves the cells
left of it alone. Records are new minima of c-1."""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tm import MEMBERS, parse

def turns(T, w, q=3, cap=10**7):
    """simulate from state q on the blank right of w (absolute positions, w[0] at 0); yield
    ('T', c, tape-list) at each turn (c = left cell of the 11) and the end ('H'|'C'|'CAP')."""
    tape = dict(enumerate(w)); pos = len(w); steps = 0; prev = None
    while steps < cap:
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if a is None: yield ('H', steps); return
        wv, d, nq = a
        # a turn: we are in B on a 1 that A just left (prev was A1 -> 0LB) and B1 -> 0RD
        if q == 1 and s == 1 and prev == (0, 1):
            lo = 0
            hi = max([k for k, v in tape.items() if v] + [pos])
            yield ('T', pos, [tape.get(i, 0) for i in range(lo, hi + 1)])
        prev = (q, s)
        tape[pos] = wv
        pos += 1 if d == 'R' else -1
        q = nq; steps += 1
        if q == 0 and tape.get(pos, 0) == 0 and all(v == 0 for k, v in tape.items() if k < pos):
            yield ('C', steps); return
    yield ('CAP', steps)

def rl(w):
    s = ''.join(map(str, w))
    return ' '.join(f"{k}{len(list(g))}" for k, g in itertools.groupby(s))
