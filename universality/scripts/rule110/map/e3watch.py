"""Watch one E3-gate run: every `every` steps, the non-stream objects
(position relative to the C2's insertion, width, speed class) over a wide
window.  python3 -I e3watch.py STATE X k d T every
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import build_chain
from r110 import from_str, to_str, step
from probe import classify
from phased import phased
st, X, k, d, T, every = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:7])
st = int(st)
w = phased(X, k)
D = 700
row, pos = build_chain(st, D, [('C2', 200), (w, d)], 2 * T + 400)
pad = T + 20
s = '0' * pad + row + '0' * 20
W = len(s); x = from_str(s); mask = (1 << W) - 1
rows = {}
want = set()
for t in range(every, T + 1, every):
    want |= {t, t - 30}
for t in range(T + 1):
    if t in want:
        rows[t] = to_str(x, W)
    x = step(x, mask)
for t in range(every, T + 1, every):
    out = classify(rows, t, 30, pad + D - 100, W - t - 40)
    rel = [(a - pad - pos[0], wd, n) for a, wd, n in out if a - pad - pos[0] > -3000]
    non = [o for o in rel if not (o[2] == 'A' and o[1] in (2, 6))]
    raw = sum(1 for o in rel if o[2] == 'A' and o[1] == 2 and o[0] > -200)
    print(t, non[:8], 'raw A5 right of -200:', raw)
