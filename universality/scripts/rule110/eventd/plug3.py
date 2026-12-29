"""One plug run in detail: K single A's at spacing g on a C2, then list the
defects near the C at the end (left lane's classifier) and the probe count.
python3 -I plug3.py K g ja jc
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
from lib import compose
import importlib.util
spec = importlib.util.spec_from_file_location('lr110', os.path.join(HERE, '..', 'left', 'r110.py'))
lr = importlib.util.module_from_spec(spec); spec.loader.exec_module(lr)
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
K, g, ja, jc = (int(a) for a in sys.argv[1:5])
GW = 300
items = [('ether', 0, 200)] + [('g', 'A', ja, g)] * K
row = compose(items + [('g', 'C2', jc, 0), ('wall', 3, GW)]).lstrip('0')
n = len(row)
cpos = n - 1 - GW - 20   # roughly where the C sits (index from the left)
T = int(1.5 * (n - GW)) + 1500
devs, last, fire = run(row, GW - 100, T)
x = int(row, 2)
for t in range(T):
    x = step(x)
W = n + T + 10
s = format(x, '0%db' % W)
# defects via left lane's r110 on the string (cell p = s[p])
d = lr.defects(s, 0, len(s))
print('probe passages', devs, 'event', fire, 'T', T)
print('defects (pos from the right end, width):', [(len(s) - 1 - a, w) for a, b, pl, pr, w in d][-12:])
