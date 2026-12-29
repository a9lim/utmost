"""Space-time defect picture near the wall: every DT steps, the defects
(distance from the wall, width) within R cells of the wall.
python3 -I st.py K g ja jc DT T R
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
from lib import compose
import importlib.util
spec = importlib.util.spec_from_file_location('lr110', os.path.join(HERE, '..', 'left', 'r110.py'))
lr = importlib.util.module_from_spec(spec); spec.loader.exec_module(lr)
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
K, g, ja, jc, DT, T, R = (int(a) for a in sys.argv[1:8])
GW = 300
row = compose([('ether', 0, 200)] + [('g', 'A', ja, g)] * K + [('g', 'C2', jc, 0), ('wall', 3, GW)]).lstrip('0')
x = int(row, 2)
for t in range(T + 1):
    if t % DT == 0:
        s = format(x & ((1 << R) - 1), '0%db' % R)
        d = lr.defects(s, 0, len(s))
        print(t, [(R - 1 - a, w) for a, b, pl, pr, w in d])
    x = step(x)
