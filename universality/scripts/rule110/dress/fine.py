"""Lab-frame defect list every dt steps between t0 and t1 (positions
relative to the gun core's position at t = 0; the gun is at -20 t / 77).

python3 -I fine.py t0 t1 dt items lo hi
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402

if __name__ == '__main__':
    t0, t1, dt = (int(z) for z in sys.argv[1:4])
    items = dlib.parse(sys.argv[4])
    lo, hi = int(sys.argv[5]), int(sys.argv[6])
    row, g0, pos = dlib.build(items, t1)
    r = dlib.Run(row, g0)
    r.advance(t0)
    while r.t <= t1:
        ds = dlib.ids_lab(r, lo, hi)
        print('%5d g%5d | %s' % (r.t, -20 * r.t // 77,
              ' '.join('%s@%d' % (n, a) for n, v, a, b in ds)), flush=True)
        r.advance(dt)
