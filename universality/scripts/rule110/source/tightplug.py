"""Does a parked C2 plug the necklaces the SAT targets, at their exact
spacings?  Gaps given in gamma units D (left to right), as satfix.

python3 -I tightplug.py D1,D2,... [reps]
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from srclib import kclass        # noqa: E402
import replay                    # noqa: E402
import satfix                    # noqa: E402

Ds = [int(z) for z in sys.argv[1].split(',')]
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 12
per = [satfix.wvec_gamma(D) for D in Ds]
print('gaps', per, 'classes l-to-r', [kclass(w) for w in per])
res = []
for jc in range(7):
    for sh in range(len(per)):
        try:
            first, tcut, f = replay.test(per, reps, 'C2:%d:30' % jc, sh)
        except ValueError as e:
            res.append('X')
            continue
        res.append('D' if first is None or first > tcut else 'L')
print(''.join(res))
