import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose
from d63fast import first_E
from d63probe2 import timeline
for k, g, nm, gd in [(1, 0, 'D1', 0), (1, 0, 'D1', 12), (2, 5, 'D2', 9), (4, 10, 'D1', 27)]:
    row = compose([('ether', 0, 70), ('g', nm, 0, 0), ('ether', 0, gd)] + [('g', 'A', 0, g)] * k + [('wall', 3, 20)]).lstrip('0')
    print(k, g, nm, gd, 'width', len(row), 'first E in 4000:', first_E(row, 4000))
    tl = timeline(row, 1500)
    print('   ', tl[:200])
