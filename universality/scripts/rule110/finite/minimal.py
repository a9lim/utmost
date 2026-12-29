"""Find which types, added to the base set, make the strict two-body LP
infeasible: rules are kept only when every input and product lies in the
allowed set (others count as leaving the model).

python3 -I minimal.py strict|dilute CAT.pkl ... -- EXTRA1,EXTRA2,...
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lp2      # noqa: E402

mode = sys.argv[1]
i = sys.argv.index('--')
pkls, extras = sys.argv[2:i], sys.argv[i + 1].split(',')
BASE = {'A', 'B', 'Bbar', 'Bhat', 'C1', 'C2', 'C3', 'D1', 'D2', 'E1', 'E2', 'E3',
        'E4', 'E5', 'Ebar', 'F', 'G1', 'H', 'W'}
allr = lp2.rules_of(mode, pkls)


def feasible(allowed):
    rs = [r for r in allr if {r[1], r[2]} | set(r[3]) <= allowed]
    types, var, rows = lp2.build(rs)
    kind, x = lp2.solve(types, var, rows)
    return kind == 'potential', len(rs)


ok, n = feasible(BASE)
print('base', ok, n, 'rules')
for e in extras:
    ok, n = feasible(BASE | {e})
    print('base +', e, ok, n, 'rules', flush=True)
acc = set(BASE)
for e in extras:
    ok, n = feasible(acc | {e})
    if ok:
        acc.add(e)
print('greedy feasible set adds:', sorted(acc - BASE))
