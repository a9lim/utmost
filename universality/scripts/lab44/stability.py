"""Perturb a long one-period fixed point by one flipped cell and follow it."""
import sys, itertools
from fixedpts import fixed_points
from attractors import period_step

prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
n = int(sys.argv[2])
P = prog.count(0); D = len(prog) - P
fp = None
for pattern in itertools.product([0, 1], repeat=P):
    if sum(2 - p for p in pattern) - D: continue
    r = fixed_points(prog, n, pattern)
    if r: fp = r[0]; break
assert fp, 'no fixed point'
assert period_step(prog, fp) == fp
print('fixed point', ''.join(map(str, fp)))
for pos in range(0, n, max(1, n // 12)):
    q = fp[:]; q[pos] ^= 1
    hist = []
    back = None
    for t in range(400):
        q = period_step(prog, q)
        if q is None: hist.append('H'); break
        if q == fp: back = t; break
        hist.append(len(q))
    print('flip at', pos, 'returns to fp after' if back is not None else 'no return;', back if back is not None else hist[-5:])
