"""Lexicographic two-body ranking for the clean collision system.

Level k: a two-body potential Psi_k (as lp2.py) that no remaining rule
raises in any context, strict (own terms drop by s_r) on as many remaining
rules as possible: one LP maximising sum s_r, 0 <= s_r <= 1.  Rules that
can be made strict are closed under adding potentials, so the optimum
makes every strictable rule strict at once.  Remove them; repeat.

Sound: every change of Psi_k is a sum of finitely many term values (one
per rule and spectator type), each <= 0, so a nonzero change is at most
-delta_k < 0; Psi_k >= 0; so after finitely many events Psi_1 stops
changing, no level-1 rule fires again, and so on down.  If every rule is
removed, every evolution of the model is finite.  Otherwise the remaining
rules are a *neutral core*: no lexicographic two-body potential makes any
of them strict while keeping the others non-increasing.

python3 -I lex.py strict|dilute|compound CAT.pkl ... [--types T1,T2,...]
  compound: every rule whose inputs and products are all catalogued
  objects (inputs of some pair in the pickles), compounds included.
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import lil_matrix      # noqa: E402
import model                             # noqa: E402
import lp2                               # noqa: E402
from lp import FIX                       # noqa: E402


def canon(n):
    """compounds.py registers A~w12#13 as A_w12n13."""
    return n.replace('~', '_').replace('#', 'n')


def compound_rules(pkls):
    """Every catalogued rule whose products are all catalogued objects.

    An object is catalogued when it is an input of some pair in the
    pickles (base gliders, families, and compounds registered by
    compounds.py).  A rule with an uncatalogued or unsettled product is
    left out, which is the same as leaving the model when it fires.
    Compounds meeting W are not catalogued, so they leave the model too.
    """
    rules, lib = model.load(pkls, FIX)
    inputs = {r.x for r in rules} | {r.y for r in rules}
    out = []
    for r in rules:
        if not r.ok:
            continue
        prods = [canon(p) if canon(p) in inputs else p for p in r.prods]
        if not all(p in inputs for p in prods):
            continue
        out.append(('%s + %s %s -> %s' % (r.x, r.y, r.cls, ' '.join(prods) or '0'), r.x, r.y, prods))
    for d in ('D1', 'D2'):
        out.append(('%s + W -> F W' % d, d, 'W', ['F', 'W']))
    out.append(('A + W -> W', 'A', 'W', ['W']))
    return out


def level(rules, types_hint=None):
    types, var, rows = lp2.build(rules)
    nv = len(var)
    names = [r[0] for r in rules]
    srow = {}
    for i, (co, rhs, lab) in enumerate(rows):
        if lab[0] == 'S':
            srow[lab[1]] = i
    ns = len(rules)
    A = lil_matrix((len(rows), nv + ns))
    b = np.zeros(len(rows))
    for i, (co, rhs, lab) in enumerate(rows):
        for k, v in co.items():
            A[i, var[k]] = v
        if lab[0] == 'S':
            A[i, nv + names.index(lab[1])] = 1.0
    A = A.tocsr()
    c = np.concatenate([np.zeros(nv), -np.ones(ns)])
    bounds = [(0, None)] * nv + [(0, 1)] * ns
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
    assert res.status == 0, res.message
    s = res.x[nv:]
    strict = [names[i] for i in range(ns) if s[i] > 1e-6]
    return strict, res.x[:nv], var


def run(rules):
    lvl = 0
    while rules:
        lvl += 1
        strict, x, var = level(rules)
        print('level %d: %d rules, %d made strict' % (lvl, len(rules), len(strict)), flush=True)
        if not strict:
            break
        keep = set(strict)
        rules = [r for r in rules if r[0] not in keep]
    return rules


if __name__ == '__main__':
    mode = sys.argv[1]
    args = [a for a in sys.argv[2:] if not a.startswith('--')]
    if mode == 'compound':
        rules = compound_rules(args)
    else:
        rules = lp2.rules_of(mode, args)
    print(mode, len(rules), 'rules', flush=True)
    core = run(rules)
    if core:
        print('NEUTRAL CORE (%d rules):' % len(core))
        for r in core:
            print('   ', r[0])
    else:
        print('ALL RULES RANKED: every evolution of the model is finite.')
