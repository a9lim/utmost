"""A stationary plug for a uniform train of single A's?  The literature
cycle (Martinez & McIntosh, 'bookcollisions' Fig. 4.37, as reported by a
Gemini scan): A + C2 -> C1, A + C1 -> F, A + F -> 4B + C2 at one class of
six; the 4 B's annihilate the next 4 A's.  7 A's in, C2 restored, nothing
out to the right.  Here: a train of K single A's at spacing g (every A
phase) hits a C (every phase), wall 300 cells beyond; a probe column 100
cells right of the C counts passages, and R110D63's event is checked.

python3 -I plug2.py [K]
"""
import sys, os
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
from lib import compose
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def E_at(x, y):
    if x & 7 != 3: return False
    k = (~y & (y + 1)).bit_length() - 1
    return k >= 2 and (y >> k) & 3 == 0

def run(row, probe, T):
    x = int(row, 2); hist = []; devs = 0; last = -1; fire = None
    for t in range(T):
        y = step(x)
        if fire is None and E_at(x, y): fire = t
        hist.append((x >> probe) & 7)
        if t >= 7 and hist[t] != hist[t - 7]:
            devs += 1; last = t
        x = y
    return devs, last, fire

K = int(sys.argv[1]) if len(sys.argv) > 1 else 40
GW = 300
res = defaultdict(list)
for c in ('C2',):
    for g in range(0, 130):
        for ja in range(3):
            for jc in range(7):
                row = compose([('ether', 0, 200)] + [('g', 'A', ja, g)] * K + [('g', c, jc, 0), ('wall', 3, GW)]).lstrip('0')
                probe = GW - 100
                T = int(1.5 * (len(row) - GW)) + 1500
                devs, last, fire = run(row, probe, T)
                res[g].append((ja, jc, devs, last, fire, T))
for g in sorted(res):
    v = res[g]
    quiet = sum(1 for ja, jc, devs, last, fire, T in v if devs == 0)
    fires = sum(1 for ja, jc, devs, last, fire, T in v if fire is not None and fire > 20)
    print('spacing', g, 'probe never disturbed:', quiet, '/', len(v), ' event fired:', fires)
