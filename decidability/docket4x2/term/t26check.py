"""The T26 SRS against Phi (t26phi.py): one visit V r E rewrites to V Phi(r) E,
or to a normal form exactly when Phi halts or r is a base point."""
import itertools, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'blocks'))
sys.path.insert(0, here)
from t26phi import Phi, HALT
import srs
rules = srs.parse(os.path.join(here, 't26.srs'))
def cells(r):
    out = []
    for a in r:
        out += ['0'] * a + ['1']
    return out
def gaps(cs):
    r, a = [], 0
    for c in cs:
        if c == '0': a += 1
        else: r.append(a); a = 0
    assert a == 0
    return r
Fr = [x for x in rules if x[0][0] == 'F']
Sr = [x for x in rules if x[0][0] == 'S']
Vr = [x for x in rules if x[0][0] == 'V']
def pstep(w):
    """F first, then S, then V: the order the machine does them in."""
    for rs in (Fr, Sr, Vr):
        w2 = srs.step(rs, w)
        if w2 is not None: return w2
    return None
def visit(r):
    """Rewrite until the next V with S and F gone, or a normal form."""
    w = pstep(['V'] + cells(r) + ['E'])
    if w is None: return None
    while True:
        if w[0] == 'V' and 'S' not in w and 'F' not in w:
            return gaps(w[1:-1])
        w2 = pstep(w)
        if w2 is None: return [] if w == ['S', 'E'] else ('nf', w)
        w = w2
base = {(), (1,), (2,)}
bad = tot = 0
for n in range(0, 8):
    for r in itertools.product(range(0, 7), repeat=n):
        if r and r[0] == 3: continue
        tot += 1
        p = Phi(list(r))
        v = visit(list(r))
        if r in base:
            ok = v is None
        elif p == HALT:
            ok = v is None or v[0] == 'nf'
        else:
            ok = v == p
        if not ok:
            bad += 1
            if bad < 10: print('MISMATCH', r, p, v)
print('checked', tot, 'mismatches', bad)
