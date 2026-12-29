"""AT1 probes: D-visit to D-visit on a tape with a fixed left end (absolute positions)."""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tm import MEMBERS, parse

T = parse(MEMBERS['AT1'])

def run_abs(w, q=3, cap=10**7):
    """Simulate from state q on the blank right of w (w[0] is absolute position 0). Yields
    (kind, state, tape list from 0 to head-1) at each frontier visit; ends with ('H',) or ('C',)."""
    tape = dict(enumerate(w)); pos = len(w); steps = 0; first = True
    hi = len(w) - 1
    while steps < cap:
        s = tape.get(pos, 0)
        if not first and s == 0 and pos > hi:
            lo = min([k for k, v in tape.items() if v] + [0, pos])
            yield ('V', q, lo, [tape.get(i, 0) for i in range(lo, pos)])
        first = False
        a = T[(q, s)]
        if a is None: yield ('H',); return
        wv, d, nq = a
        tape[pos] = wv
        if wv: hi = max(hi, pos)
        pos += 1 if d == 'R' else -1
        q = nq; steps += 1
        if q == 0 and tape.get(pos, 0) == 0 and all(v == 0 for k, v in tape.items() if k < pos):
            yield ('C',); return
    yield ('CAP',)

def rl(w):
    s = ''.join(map(str, w))
    return ' '.join(f"{k}{len(list(g))}" for k, g in itertools.groupby(s))
