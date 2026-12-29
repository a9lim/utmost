"""Times at which something passes the probe column (bursts of deviations),
and the left end of the absorbing zone (rightmost stream object) over time.
python3 -I bursts.py STATE JUNK T
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'left')); sys.path.insert(0, HERE)
from plug import make, step
state, junk, T = int(sys.argv[1]), sys.argv[2], int(sys.argv[3])
row, i, probe = make(state, junk, L=int(1.2 * T * 2 / 3) + 500)
x = int(row, 2)
hist = []; devs = []
for t in range(T):
    hist.append((x >> probe) & 7)
    if t >= 7 and hist[t] != hist[t - 7]:
        devs.append(t)
    x = step(x)
bursts = []
for t in devs:
    if bursts and t - bursts[-1][1] <= 30:
        bursts[-1][1] = t
    else:
        bursts.append([t, t])
print(len(bursts), 'bursts')
print([b[0] for b in bursts])
print('gaps', [b[0] - a[0] for a, b in zip(bursts, bursts[1:])])
