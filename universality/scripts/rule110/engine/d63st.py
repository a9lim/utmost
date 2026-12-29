"""Coarse space-time defect diagram: '#' where the row breaks the ether's
period 14 (cell i != cell i+14), measured from the wall (right end), one
line per 15 steps."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose
from d63fast import step, E_at
def diagram(row, T, every=15, width=120):
    x = int(row, 2)
    for t in range(T):
        y = step(x)
        ev = E_at(x, y)
        if t % every == 0 or ev:
            s = bin(x)[2:]
            n = len(s)
            line = []
            for d in range(width, 0, -1):    # distance from the wall
                i = n - d
                if i - 14 < 0: line.append(' '); continue
                line.append('#' if s[i] != s[i - 14] else '.')
            print('%5d %s%s' % (t, ''.join(line), '  E' if ev else ''))
        x = y
if __name__ == '__main__':
    k, g, nm, gd = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
    T = int(sys.argv[5])
    items = [('ether', 0, 70)] + ([('g', nm, 0, 0), ('ether', 0, gd)] if nm != '-' else []) + [('g', 'A', 0, g)] * k + [('wall', 3, 20)]
    diagram(compose(items).lstrip('0'), T)
