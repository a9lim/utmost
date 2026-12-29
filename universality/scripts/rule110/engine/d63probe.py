import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, SPEC
from d63fast import first_E, blocks, dev
CUTS = [3, 6, 7, 9, 10, 11, 12, 13]
print('bare ether walls, first E within 3000 steps, by cut and ether phase:')
for cut in CUTS:
    print('  cut', cut, [first_E(compose([('ether', ph, 70), ('wall', cut, 30)]).lstrip('0'), 3000) for ph in range(14)])
# the two D rows that did not halt
for nm in ('D1', 'D2'):
    for j in range(SPEC[nm][0]):
        for gap in range(14):
            for cut in CUTS:
                try: row = compose([('ether', 0, 70), ('g', nm, j, 0), ('wall', cut, 10 + gap)]).lstrip('0')
                except Exception: continue
                if first_E(row, 600) is None:
                    d = dev(row, 600)
                    print('no E in 600:', nm, j, gap, cut, 'first E in 3000:', first_E(row, 3000), 'deviations', d[:3], 'blocks', blocks(row, 600)[-60:])
