"""A sparse Farkas certificate ("engine") for a lex neutral core.

Runs lex.py's levels, then lp2.solve on the remaining rules: the dual ray
is a vertex, so it is a small nonnegative combination of rule instances in
contexts (S rows, and spectator rows (L/R, rule, z) = "rule fires with a z
on that side") whose net effect on every pair count and type count is
>= 0 -- no two-body potential can see it go down.

python3 -I engine.py strict|compound CAT.pkl ...
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np      # noqa: E402
import lex              # noqa: E402
import lp2              # noqa: E402

mode = sys.argv[1]
args = sys.argv[2:]
rules = lex.compound_rules(args) if mode == 'compound' else lp2.rules_of(mode, args)
core = lex.run(rules)
types, var, rows = lp2.build(core)
kind, y = lp2.solve(types, var, rows)
assert kind == 'ray'
sw = sum(y[i] for i in range(len(rows)) if rows[i][2][0] == 'S')
print('engine (%d rows, S weight normalised to 1):' % sum(1 for v in y if v > 1e-9))
for i in np.argsort(-y):
    if y[i] < 1e-9:
        break
    print('   %.4f  %s' % (y[i] / sw, rows[i][2]))
