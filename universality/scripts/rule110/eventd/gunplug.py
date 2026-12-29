"""Cook's gun feeding a C parked to its right: does the C become a plug for
the gun's A stream (nothing reaching a probe between it and the wall)?
Row: ether lead, gun, gap, C (C1/C2/C3, every phase), gap, wall.
python3 -I gunplug.py T
"""
import sys, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
from lib import compose
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def E_at(x, y):
    if x & 7 != 3: return False
    k = (~y & (y + 1)).bit_length() - 1
    return k >= 2 and (y >> k) & 3 == 0
T = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
GW = 400
res = Counter(); good = []
for c in ('C2', 'C1', 'C3'):
    for jc in range(7):
        for gap in range(10, 10 + 14 * 6, 2):
            row = compose([('g', 'gun', 0, 0), ('g', c, jc, gap), ('wall', 3, GW)], lead=int(0.3 * T) + 200)
            x = int(row, 2); hist = []; devs = []; fire = None
            probe = GW - 150
            for t in range(T):
                y = step(x)
                if fire is None and E_at(x, y): fire = t
                hist.append((x >> probe) & 7)
                if t >= 7 and hist[t] != hist[t - 7]: devs.append(t)
                x = y
            late = [t for t in devs if t > T // 2]
            key = (c, 'dark second half' if not late else 'lit', fire is not None)
            res[key] += 1
            if not late: good.append((c, jc, gap, len(devs), devs[-1] if devs else None, fire))
for k, v in sorted(res.items()): print(k, v)
for gd in good[:12]: print(gd)
