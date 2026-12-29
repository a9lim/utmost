"""Cook's gun with a dressing, printed in the gun's frame once per gun
period: the identified defects between gun - left and gun + right
(positions relative to the core's first cell), whether the core is intact.

python3 -I gview.py T items [left] [right] [every]
  items: comma-separated name:j:gap left to right, one of them gun:0:gap,
  e.g.  Ebar:0:0,gun:0:40   or  gun:0:0,Ebar:3:20,C2:0:10
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402


if __name__ == '__main__':
    T = int(sys.argv[1])
    items = dlib.parse(sys.argv[2])
    left = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    right = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    every = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    row, g0, pos = dlib.build(items, T)
    r = dlib.Run(row, g0)
    for k in range(T // 77 + 1):
        if k % every == 0:
            ds = dlib.ids_rel(r, left, right)
            alive = dlib.gun_alive(r)
            txt = ' '.join('%s@%d' % (n, a) for n, _, a, b in ds
                           if not (n == 'A' and a > 60) and not (n == 'B' and a < -20))
            nA = sum(1 for n, _, a, b in ds if n == 'A' and a > 60)
            nB = sum(1 for n, _, a, b in ds if n == 'B' and a < -20)
            print('%5d %s A%d B%d | %s' % (r.t, 'G' if alive else '.', nA, nB, txt), flush=True)
        r.advance(77)
