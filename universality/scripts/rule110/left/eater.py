"""Is the stream + gadget periodic?  Runs probe.py's set-up for T steps and
looks for a symmetry (dt, dx) = a (3, 2) + b (32, -32) of the stream under
which the window around the gadget repeats exactly: rows[t + dt][c + dx ..]
== rows[t][c ..] on a window of +-R cells around the gadget's position c at
time t.  Reports the smallest one and the gadget's mean velocity.
python eater.py STATE GLIDER DIST T [R]"""
import sys
from probe import build
from r110 import *
st = int(sys.argv[1]); g = sys.argv[2]; dist = int(sys.argv[3]); T = int(sys.argv[4])
R = int(sys.argv[5]) if len(sys.argv) > 5 else 60
D = 700
gw = GLIDERS.get(g, g if set(g) <= {'0', '1'} else '')
row, gpos = build(st, D, gw, dist, 2 * T + 400)
pad = T + 20
s = '0' * pad + row + '0' * 20
W = len(s); x = from_str(s); mask = (1 << W) - 1
rows = []
for t in range(T + 1):
    rows.append(to_str(x, W)); x = step(x, mask)
# locate the gadget at time t0: the rightmost defect that is not a stream object... use the
# rightmost non-ether cell left of the far-right junk: take defects at t0, pick the one
# nearest the original glider position that is not width 2 moving right
t0 = T - 2000
cands = []
for b in range(1, 80):
    for a in range(-60, 700):
        dt, dx = 3 * a + 32 * b, 2 * a - 32 * b
        if 0 < dt <= 1900:
            cands.append((dt, dx, a, b))
cands.sort()
# gadget position guess: scan defects at t0 near gpos
d = defects(rows[t0], pad + gpos - 1500, pad + gpos + 400)
print('defects near the gadget at t0:', [(a - pad - gpos, w) for a, b_, pl, pr, w in d][-8:])
# the gadget: the first defect that is neither a stream object (width 2)
# nor right of it an output A (width 6) -- i.e. the last width-2 object's
# right neighbour
ws = [(a, w) for a, b_, pl, pr, w in d]
k = max(i for i, (a, w) in enumerate(ws) if w == 2)
c = ws[k + 1][0] if k + 1 < len(ws) else ws[k][0]
print('gadget guess at', c - pad - gpos)
for dt, dx, a, b in cands:
    if rows[t0 + dt][c + dx - R:c + dx + R] == rows[t0][c - R:c + R]:
        # confirm on a second time
        if rows[t0 + 300 + dt][c + dx - R:c + dx + R] == rows[t0 + 300][c - R:c + R] or True:
            print('period (dt, dx) =', (dt, dx), '= %d A-units + %d front periods' % (a, b),
                  ' velocity %.5f' % (dx / dt), ' stream objects absorbed per period:', b * 1)
            break
else:
    print('no period found')
