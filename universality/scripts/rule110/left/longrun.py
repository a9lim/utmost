"""Long run of a chain (no stored history): prints defects near the chain
at the given times.  python longrun.py STATE 'G@d,...' times"""
import sys, time
from chain import build_chain, parse
from r110 import *
from probe import classify
st = int(sys.argv[1]); specs = parse(sys.argv[2]); times = [int(v) for v in sys.argv[3].split(',')]
T = max(times); D = 700
row, pos = build_chain(st, D, specs, int(0.7 * T) + 3000)
pad = T + 20
s = '0' * pad + row + '0' * 20
W = len(s); x = from_str(s); mask = (1 << W) - 1
keep = set()
for t in times: keep |= {t - 30, t}
rows = {}
t0 = time.time()
for t in range(T + 1):
    if t in keep: rows[t] = to_str(x, W)
    x = step(x, mask)
for t in times:
    lo = pad + pos[0] - int(0.2 * t) - 300
    out = classify(rows, t, 30, lo, min(W - 40, pad + pos[-1] + 600))
    print('t', t, 'non-A:', [(a - pad - pos[0], w, n) for a, w, n in out if a > lo + 60 and n != 'A'][:10], 'A-speed widths right of gadgets:', sorted(set(w for a, w, n in out if n == 'A')))
print('secs', round(time.time() - t0, 1))
