"""Three guns in a row (a phalanx): gun 2 sits between two cavities.  Checks
that the whole window is gun-frame periodic and that the outer streams
(gun 1's B's ahead, gun 3's A's behind) are pristine.

python3 -I three.py L1 L2 T
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav
from srclib import a_gaps
from thresh import gun_state


def main():
    L1, L2, T = map(int, sys.argv[1:4])
    row, lead = cav.build([('g', 'gun', 0, 0), ('g', 'gun', 0, L1), ('g', 'gun', 0, L2)], T + 77 * 20)
    g = cav.gun_cores(row, 3)
    r = cav.Run(row)
    r.go(T)
    p = [round(x - 20 * r.t / 77) for x in g]
    objs = r.objects(p[0] - 50, p[2] + 1500)
    print('guns', g, 'sep', g[1] - g[0], g[2] - g[1])
    print(' '.join('%s@%d' % (nm.split('#')[0], ab[0] - p[0]) for nm, v, ab in objs)[:400])
    right = [o for o in objs if o[2][0] > p[2] + 100]
    print('gun 3 rear classes', ''.join('-' if k is None else str(k) for k in a_gaps(right)))
    front = r.defects(p[0] - 1200, p[0] - 80)
    print('gun 1 front widths', ''.join('%x' % w for a, b, w in front))
    print('states', [gun_state(r, x) for x in g])


if __name__ == '__main__':
    main()
