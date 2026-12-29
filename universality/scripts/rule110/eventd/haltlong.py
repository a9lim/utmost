"""haltpair at distance: K later A's, C2, D, 3 earlier A's, wall WG cells
beyond.  Prints the event time against the D's free-flight arrival
(5 * distance), and whether a probe just left of the wall saw anything
after the 3 earlier A's.  python3 -I haltlong.py K WG g
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
from lib import compose
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def E_at(x, y):
    if x & 7 != 3: return False
    k = (~y & (y + 1)).bit_length() - 1
    return k >= 2 and (y >> k) & 3 == 0
K, WG, g = (int(a) for a in sys.argv[1:4])
for d in ('D1', 'D2'):
    for ja, jc, jd in ((0, 0, 0), (1, 2, 3), (2, 4, 6), (0, 6, 9)):
        tail = [('g', 'A', ja, g)] * 3 + [('wall', 3, WG)]
        row = compose([('ether', 0, 200)] + [('g', 'A', ja, g)] * K + [('g', 'C2', jc, g // 2), ('g', d, jd, 6)] + tail).lstrip('0')
        dist = len(compose([('g', d, jd, 6)] + tail).lstrip('0'))
        x = int(row, 2); fire = None; T = 5 * dist + 3000
        for t in range(T):
            y = step(x)
            if E_at(x, y): fire = t; break
            x = y
        print(d, (ja, jc, jd), 'D at distance', dist, 'free flight', 5 * dist, 'event at', fire)
