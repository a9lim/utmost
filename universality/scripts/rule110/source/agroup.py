"""Do A-speed groups fire eventD at a W wall?  A^n in Martinez's canonical
form (EM ether, '111110' * n), the compact A^4, and the front's five-A
object, at every phase, many gaps, five wall cuts.
python3 -I agroup.py
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
sys.path.insert(0, os.path.join(HERE, '..', 'engine'))
from d63fast import first_E
from gliders import ether_word, phase_of, evolve_both
from lib import trim
EM = '11111000100110'
ES = '00010011011111'
groups = {'A%d' % n: EM * 6 + '111110' * n + EM * 6 for n in range(1, 6)}
groups['A4c'] = ES * 6 + '0000000101' + ES * 6
for name, w in groups.items():
    fired = 0; tot = 0
    for j in range(3):
        wj = w if j == 0 else trim(evolve_both(w, j)[0][j + 2:-(j + 2)])
        pr = phase_of(wj[-14:])
        for gap in range(0, 60, 1):
            for cut in (3, 7, 9, 11, 13):
                f = gap
                while (pr + 14 + f) % 14 != cut:
                    f += 1
                row = ether_word((phase_of(wj[:14]) - 1400) % 14, 1400) + wj + ether_word(pr, f + 1)
                if row[-1] != '1':
                    continue
                row = row.lstrip('0')
                tot += 1
                e = first_E(row, 1200)
                if e is not None and e > 5:
                    fired += 1
    print(name, 'fires', fired, 'of', tot)
