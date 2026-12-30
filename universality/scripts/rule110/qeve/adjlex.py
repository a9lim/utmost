"""Lexicographic levels of adjacent-plus-pairs potentials (adj.py) on the
marked T2 + Bbar_w10n19 rules.

Level k: Phi_k (adj.py's form) non-increasing on every rule still in play
and on the marked cycle, strict on as many rules in play as one LP can make
it (maximise sum s_r, 0 <= s_r <= 1).  The strict ones are removed.  Sound
as lex.py: after the last event of levels < k only rules in play fire, so
Phi_k never rises again and its strict rules fire finitely often.  Each
level is re-checked in exact rationals before its rules are removed.

    python3 -I adjlex.py [--pairs-only] [--save=LEVELS.tsv] CAT.pkl ...
(--save appends each verified level's rules and resumes from them; a
resumed run trusts the file's earlier levels.)
"""
import os
import sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import coo_matrix      # noqa: E402
import adj                               # noqa: E402


def level(var, rows, free, live, cyc):
    """One LP over the rows of rules in `live | cyc`."""
    play = live | cyc
    use = [i for i, (co, r, lab, nm) in enumerate(rows)
           if (lab[0] == 'S' and lab[1] in play) or lab[0] in ('A', 'B') or (nm & play)]
    cand = sorted(live)
    sidx = {n: t for t, n in enumerate(cand)}
    nv = len(var)
    I, J, V = [], [], []
    for t, i in enumerate(use):
        co, r, lab, nm = rows[i]
        for k, v in co.items():
            I.append(t); J.append(var[k]); V.append(v)
        if lab[0] == 'S' and lab[1] in sidx:
            I.append(t); J.append(nv + sidx[lab[1]]); V.append(1.0)
    A = coo_matrix((V, (I, J)), shape=(len(use), nv + len(cand))).tocsr()
    c = np.zeros(nv + len(cand))
    bounds = []
    for k, j in sorted(var.items(), key=lambda t: t[1]):
        if k in free:
            bounds.append((None, None))
        else:
            bounds.append((0, None))
            c[j] = 1e-7
    c[nv:] = -1.0
    bounds += [(0, 1)] * len(cand)
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(use)), bounds=bounds, method='highs')
    strict = {n for n in cand if res.x[nv + sidx[n]] > 1e-6}
    return res, use, strict


def check(var, rows, free, use, strict, xs):
    rws = [rows[i] for i in use]
    rhs = [0] * len(rws)
    for mode in [('limit', 10 ** 4), ('grid', 84), ('grid', 2520), ('limit', 10 ** 6), ('limit', 10 ** 8)]:
        q = {}
        for k, j in var.items():
            if k in free:
                continue
            v = Fraction(xs[j]).limit_denominator(mode[1]) if mode[0] == 'limit' else \
                Fraction(round(xs[j] * mode[1]), mode[1])
            q[k] = v if v > 0 else Fraction(0)
        need = {}
        for co, _, lab, _n in rws:
            if lab[0] in ('A', 'B'):
                fk = [k for k in co if k in free][0]
                s = sum(v * q[k] for k, v in co.items() if k not in free)
                need[fk] = max(need.get(fk, s), s)
        for k in free:
            q[k] = need.get(k, Fraction(0))
        ok = True
        worst = None
        for co, _, lab, _n in rws:
            s = sum(v * q[k] for k, v in co.items())
            if s > 0:
                ok = False
                break
            if lab[0] == 'S' and lab[1] in strict:
                worst = s if worst is None else max(worst, s)
        if ok and (worst is None or worst < 0):
            return True, worst
    return False, None


if __name__ == '__main__':
    pairs_only = '--pairs-only' in sys.argv
    save = next((a[7:] for a in sys.argv if a.startswith('--save=')), None)
    pk = [a for a in sys.argv[1:] if not a.startswith('--')]
    rules, cyc = adj.load(pk)
    var, rows, free, own = adj.build(rules, adjacent=not pairs_only)
    live = {r[0] for r in rules} - cyc
    done = set()
    if save and os.path.exists(save):
        done = {l.split('\t', 1)[1].rstrip('\n') for l in open(save)}
        live -= done
        print('resuming: %d rules already ranked in %s' % (len(done), save))
    print('%d rules in play, %d in the marked cycle, %d rows' % (len(live), len(cyc), len(rows)), flush=True)
    k = 0
    while live:
        k += 1
        res, use, strict = level(var, rows, free, live, cyc)
        if not strict:
            break
        ok, worst = check(var, rows, free, use, strict, res.x)
        print('level %d: %d strict, exact check %s (largest strict own term %s)' % (
            k, len(strict), 'VERIFIED' if ok else 'FAILED', worst), flush=True)
        if not ok:
            break
        live -= strict
        if save:
            with open(save, 'a') as f:
                for n in sorted(strict):
                    f.write('%d\t%s\n' % (k, n))
    if live:
        print('CORE (%d rules):' % len(live))
        for n in sorted(live):
            print('   ', n)
    else:
        print('ALL RULES RANKED but the marked cycle.')
