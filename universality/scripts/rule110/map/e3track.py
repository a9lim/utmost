"""Track every non-stream object after injecting X (phase k) G cells right
of a settled E3: positions relative to E3's predicted position, at a list of
times after the injection.  python3 -I e3track.py STATE X k G T0 t1,t2,...
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import build_chain
from r110 import ES
from probe import classify
from phased import phased
from e3inject import evolve, gadget_at, PER
st, X, k, G, T0 = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
times = [int(a) for a in sys.argv[6].split(',')]
T1 = max(times)
D = 700
row, pos = build_chain(st, D, [('C2', 200)], 2 * (T0 + T1) + 600)
pad = T0 + T1 + 40
s = '0' * pad + row + '0' * 40
r0, snaps = evolve(s, T0, keep={T0 - 30, T0})
g, gw, gn, out = gadget_at(snaps, T0, pad + D - 200 - T0 // 2, len(s) - T0 - 60)
As = [a for a, w, n in out if n == 'A' and a > g]
i = g + G
while not (r0[i:i + 14] == ES and all(abs(i - a) > 40 and abs(i + 63 - a) > 40 for a in As)):
    i += 1
s1 = r0[:i] + phased(X, k) + r0[i:]
keep = set()
for t in times:
    keep |= {t, t - 30}
_, rows = evolve(s1, T1, keep=keep)
v = PER[st][1] / PER[st][0]
for t in times:
    o = classify(rows, t, 30, g + int(v * t) - 300, len(s1) - t - 60)
    e3 = g + v * t
    non = [(int(a - e3), w, n) for a, w, n in o if not (w == 2 or (n == 'A' and w == 6))]
    print(t, 'inj at', i - g, non[:6])
