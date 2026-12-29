"""Print a turnover chain: phase, length, pushes, ones, and the window."""
import sys, random
from sim import parse
from window import realize, turn
prog = parse(sys.argv[1]); n = int(sys.argv[2]); seed = int(sys.argv[3])
mode = sys.argv[4] if len(sys.argv) > 4 else 'rand'
N = len(prog); phi = 0
p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
rng = random.Random(seed)
if mode == 'rand':
    w = [rng.randint(0, 1) for _ in range(p)]
elif mode == 'zero':
    w = [0] * p
elif mode == 'one':
    w = [1] * p
else:
    pat = [int(c) for c in mode]
    w = [pat[i % len(pat)] for i in range(p)]
q = realize(prog, phi, n, w)
for i in range(60):
    if n == 0:
        print('length 0 at phase', phi, 'command', 'D' if prog[phi] else 'P'); break
    phi2, q, n2, w = turn(prog, phi, q, n)
    print('%3d phi %2d n %5d p %4d ones %4d mu %.3f  %s' % (i, phi, n, len(w), sum(w), sum(w) / max(1, len(w)), ''.join(map(str, w))[:100]))
    phi, n = phi2, n2
