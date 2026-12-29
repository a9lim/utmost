"""Print the two-body LP certificate for base + extra types.
python3 -I cert.py strict|dilute CAT.pkl ... -- EXTRA,...|- [TOP]"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np   # noqa: E402
import lp2           # noqa: E402

BASE = {'A', 'B', 'Bbar', 'Bhat', 'C1', 'C2', 'C3', 'D1', 'D2', 'E1', 'E2', 'E3',
        'E4', 'E5', 'Ebar', 'F', 'G1', 'H', 'W'}
mode = sys.argv[1]
i = sys.argv.index('--')
pkls = sys.argv[2:i]
extra = set() if sys.argv[i + 1] == '-' else set(sys.argv[i + 1].split(','))
top = int(sys.argv[i + 2]) if len(sys.argv) > i + 2 else 40
allowed = BASE | extra
rs = [r for r in lp2.rules_of(mode, pkls) if {r[1], r[2]} | set(r[3]) <= allowed]
types, var, rows = lp2.build(rs)
kind, x = lp2.solve(types, var, rows)
print(kind, len(rs), 'rules')
if kind == 'ray':
    for j in np.argsort(-x)[:top]:
        if x[j] < 1e-9:
            break
        print('   %.4f  %s' % (x[j], rows[j][2]))
