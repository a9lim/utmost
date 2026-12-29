"""Look at a plug candidate: defects (position relative to the junk,
width, speed class) at a few times, via the left lane's classifier.
python3 -I look.py STATE JUNK T1,T2,...
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'left'))
sys.path.insert(0, HERE)
from plug import make, step
from probe import classify
state = int(sys.argv[1]); junk = sys.argv[2]
times = [int(t) for t in sys.argv[3].split(',')]
row, i, probe = make(state, junk, L=int(sys.argv[4]) if len(sys.argv) > 4 else 2000)
T = max(times) + 1
pad = T + 20
s = '0' * pad + row
W = len(s)
x = int(s, 2)
keep = set()
for t in times: keep |= {t, t - 30}
rows = {}
for t in range(T):
    if t in keep:
        rows[t] = format(x, '0%db' % W)[-W:]
    x = step(x)
for t in times:
    out = classify(rows, t, 30, max(0, pad - t + 300), W - 40)
    o = [(a - pad - i, w, n) for a, w, n in out]
    st = [a for a, w, n in o if (w, n) == (2, 'A')]
    other = [z for z in o if (z[1], z[2]) != (2, 'A')]
    print('t', t, 'stream objects', len(st), 'rightmost at', max(st) if st else None, '| others', other[:30])
