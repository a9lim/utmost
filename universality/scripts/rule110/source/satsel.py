"""Converters of the front's stream whose output is any shift of a run of
single A's with a given necklace: satconv's encoding plus one selector per
(gap tuple, c1 mod 160), exactly one true, each forcing the output classes
to its word (satfix.target).  One solve per period P = n u + a (3, 2).

python satsel.py N A0 A1 W NECK [lam_off] [Dmin] [budget] [astep]
"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import satconv                       # noqa: E402
import satfix                        # noqa: E402


def run(N, A, W, neck, lam_off=0, Dmin=60, budget=2_000_000, csub=160):
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    b, cvar, ovar, basis, info = satconv.build(N, A, W, lam_off, verbose=False)
    T, X = info[0], info[1]
    b.cl.pop()          # drop the pass-through exclusion (the target excludes it)
    tuples = satfix.gap_tuples(N, list(neck)[::-1], Dmin)
    sel = {}
    for Ds in tuples:
        for c1 in range(csub):
            lits = satfix.target(Ds, c1, basis, T, X, ovar)
            sv = b.new()
            sel[sv] = (Ds, c1)
            for l in lits:
                b.cl.append([-sv, l])
    svs = list(sel)
    b.cl.append(svs)
    enc = CardEnc.atmost(lits=svs, bound=1, top_id=b.n, encoding=EncType.seqcounter)
    s = Solver(name='cadical153', bootstrap_with=b.cl + enc.clauses)
    t0 = time.time()
    s.conf_budget(budget)
    r = s.solve_limited()
    dt = round(time.time() - t0, 1)
    res = 'unknown' if r is None else ('SAT' if r else 'UNSAT')
    line = 'n %d a %d T %d X %d W %d off %d neck %s tuples %d %s %ss' % (
        N, A, T, X, W, lam_off, ','.join(map(str, neck)), len(tuples), res, dt)
    hit = None
    if r:
        model = set(l for l in s.get_model() if l > 0)
        chosen = [sel[v] for v in svs if v in model]
        win0 = ''.join('1' if cvar[0][o] in model else '0' for o in range(W + 1))
        outv = {k: (v in model) for k, v in ovar.items()}
        line += ' HIT %s win %s' % (chosen, win0)
        hit = (chosen, win0, outv)
    print(line, flush=True)
    return hit


if __name__ == '__main__':
    N, A0, A1, W = (int(a) for a in sys.argv[1:5])
    neck = tuple(int(c) for c in sys.argv[5].split(','))
    off = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    Dmin = int(sys.argv[7]) if len(sys.argv) > 7 else 60
    budget = int(sys.argv[8]) if len(sys.argv) > 8 else 2_000_000
    astep = int(sys.argv[9]) if len(sys.argv) > 9 else 1
    for A in range(A0, A1 + 1, astep):
        run(N, A, W, neck, off, Dmin, budget)
