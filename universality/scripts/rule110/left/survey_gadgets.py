"""Survey: each single glider (and a few at two distances) as the gadget."""
import sys
from gadget import analyse
from r110 import GLIDERS
names = [n for n in GLIDERS if not n.startswith('A')]
for st in (3, 4):
    for n in names:
        for d in (200, 233):
            r = analyse(st, [(n, d)], T=6000)
            if r['status'] == 'periodic':
                outw = [w for p, w, k in r['outputs_3_periods']]
                print(st, n, d, 'period', r['period'], 'in', r['objects_in'], 'v %.4f' % r['velocity'],
                      'out widths (3 periods)', outw, flush=True)
            else:
                print(st, n, d, r['status'], flush=True)
