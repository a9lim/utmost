"""The D-visit map of a member: from D on the blank just right of word w (tape order, w[0] at
cell 0, blanks to the left), run to the next D on a blank with only blanks to its right.
Returns ('V', w', steps, events) or ('H'|'C'|'CAP', ...). events lists the walk starts (A entered
from C or from B) as (cell, state-before)."""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tm import MEMBERS, parse

def dv(T, w, cap=10**7):
    tape = dict(enumerate(w)); pos = len(w); q = 3; n = 0; ev = []
    first = True
    while n < cap:
        s = tape.get(pos, 0)
        if q == 3 and s == 0 and not first and all(v == 0 for k, v in tape.items() if k >= pos):
            hi = max([k for k, v in tape.items() if v] + [-1])
            lo = min([k for k, v in tape.items() if v] + [0])
            return 'V', [tape.get(i, 0) for i in range(min(lo, 0), pos)], n, ev, min(lo, 0)
        first = False
        a = T[(q, s)]
        if a is None: return 'H', n, ev
        wv, d, nq = a
        if nq == 0 and q != 0: ev.append((pos - 1 if d == 'L' else pos + 1, q))
        tape[pos] = wv
        pos += 1 if d == 'R' else -1
        q = nq; n += 1
        if q == 0 and all(v == 0 for k, v in tape.items() if k <= pos): return 'C', n, ev
    return 'CAP', n, ev

def rl(w):
    s = ''.join(map(str, w)).lstrip('0')
    return ' '.join(f"{'1' if k == '1' else '0'}{len(list(g))}" for k, g in itertools.groupby(s))
