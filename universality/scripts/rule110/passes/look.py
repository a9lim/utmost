"""Print the last K cells of each row (right-aligned at the wall) around a D
or A hit on a W wall, marking rows where eventD holds.  look.py name j gap T K"""
import sys
sys.path[:0] = ['../wall', '../engine']
from lib import compose
from d63fast import step, E_at
nm, j, gap, T, K = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
if nm == 'W':
    row = compose([('ether', 0, 84), ('wall', 3, 30 + gap)]).lstrip('0')
else:
    row = compose([('ether', 0, 84), ('g', nm, j, 0), ('wall', 3, 30 + gap)]).lstrip('0')
x = int(row, 2)
for t in range(T):
    y = step(x)
    s = format(x & ((1 << K) - 1), '0%db' % K)
    print('%4d %s %s %s' % (t, s, format(x & 7, '03b'), 'E' if E_at(x, y) else ''))
    x = y
