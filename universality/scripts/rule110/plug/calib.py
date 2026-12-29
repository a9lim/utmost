"""Calibration of plib.py against the eventD lane's haltpair.py: a C2 then a
D1/D2 dropped into a uniform stream (three earlier A's ahead), cut at W.
Expected: k = 4 and k = 0 fire, k = 1 does not, no D never.

python3 -I calib.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plib
from plib import *
# calibration: k=4 stream, C2, D1 (haltpair analogue) and no-D control
for k in (4, 0, 1):
  for D in ('D1', 'D2', None):
    fires = 0; n = 0
    for jc in range(0, 7, 2):
      for jd in range(0, 10, 3):
        items = uniform_stream(k, 60, 30)
        vC = place_right('A', items[-1][1], 'C2', jc, 30)
        items.append(('C2', vC))
        if D:
            vD = place_right("C2", vC, D, jd, 20, t0=max(vC[0], jd))
            items.append((D, vD))
        # three earlier A's ahead
        g, vlast = items[-1]
        w = wvec(k, 60)
        vA = place_right(g, vlast, 'A', 0, 40, t0=max(vlast[0], 0))
        for i in range(3):
            items.append(('A', (vA[0] + i * w[0], vA[1] + i * w[1])))
        t0 = max(v[0] for g, v in items)
        row, xc = finite_row(items, t0, lead=300, wall_gap=200)
        r = Run(row, xc, t0)
        r.step(2500)
        n += 1
        fires += r.fire is not None
        if D is None: break
      if D is None and jc > 0: break
    print(k, D, fires, 'of', n)
