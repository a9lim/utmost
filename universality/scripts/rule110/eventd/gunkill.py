"""Cook's gun walking into a C parked on its left (the gun moves left at
20/77): does the death debris send something to a far W wall that fires
eventD?  All gun A's emitted before the death are ahead of anything born
at the death point, so a D born there would arrive in the dark.
Row: ether lead, C (C1/C2/C3/Ebar/D1 placeholders, every phase), gap, gun,
wall WG beyond.  python3 -I gunkill.py WG T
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
WG = int(sys.argv[1]); T = int(sys.argv[2])
res = Counter(); hits = []
for c in ('C1', 'C2', 'C3', None):
    for jc in range(7 if c else 1):
        for gap in range(0, 98, 2):
            items = ([('g', c, jc, 0)] if c else []) + [('g', 'gun', 0, gap), ('wall', 3, WG)]
            row = compose(items, lead=T // 2 + 300)
            x = int(row, 2); fire = None
            for t in range(T):
                y = step(x)
                if E_at(x, y): fire = t; break
                x = y
            ok = fire is not None and fire > 50
            res[(c, ok)] += 1
            if ok: hits.append((c, jc, gap, fire))
for k in sorted(res, key=str): print(k, res[k])
print(len(hits), hits[:20])
