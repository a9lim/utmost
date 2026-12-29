"""Read off a sweep table's halting event: run it (padded) on every row of N
cells behind ether, and at every round tabulate features of the row x and
its successor y = next x against whether that round halts.  Features: the
last 3 cells of x, the trailing run of 1s of y (its length L and the 2
cells in front), the same for x.  A feature tuple whose rounds all agree is
printed with its verdict; mixed tuples are flagged.
evfeat.py vals N R spec [feature-set]"""
import sys
from collections import defaultdict
sys.path.insert(0, __import__('os').path.dirname(__file__))
from d36check import nxt
from evcmp import table
vals = [int(c) for c in sys.argv[1]]; N, R = int(sys.argv[2]), int(sys.argv[3]); spec = sys.argv[4]
fs = sys.argv[5] if len(sys.argv) > 5 else 'a'
T = table(spec, len(vals))
def trail(y):
    k = 0
    while k < len(y) and y[-1 - k] == 1: k += 1
    front = tuple(y[-k - 1 - i] if k + 1 + i <= len(y) else 0 for i in range(3))
    return k, front
def feats(x, y, z):
    Lx, fx = trail(x); Ly, fy = trail(y)
    if fs == 'a': return (tuple(x[-3:]), Ly, fy[:2])
    if fs == 'b': return (tuple(x[-4:]), Ly % 3, fy[:2])
    if fs == 'c': return (tuple(x[-3:]), Ly, fy[:3], Lx)
    if fs == 'd': return (tuple(x[-5:]), tuple(y[-7:]))
    if fs == 'e': return (tuple(x[-3:]), Ly, fy[:2], tuple(z[-3:]))
    if fs == 'f': return (tuple(x[-9:]), tuple(y[-10:]))
    if fs == 'g': return (Lx, fx, Ly, fy)
def runrounds(x, R):
    """Per-round halt labels, with its own simulation (like evcmp.run)."""
    row = [0] + x
    tape = {i: (2 if c else 1) for i, c in enumerate(row)}
    h, q, k, fuel = 0, 0, 0, 0
    while k < R:
        s = tape.get(h, 0); a = T[(q, s)]
        if a is None: return k, True
        if a == 'U': return k, None
        w, d, q2 = a
        turn = (q == 0 and s == 0 and d == 1)
        tape[h] = w; h += d; q = q2; fuel += 1
        if fuel > 12 * (len(row) + k + 5) ** 2: return k, None
        if turn and tape.get(h, 0) in (1, 2):
            k += 1
    return k, False
tab = defaultdict(lambda: [0, 0])
pre = [int(c) for c in '11111000100110' * 6]
for v in range(1 << (N - 1)):
    x0 = pre + [int(b) for b in format(2 * v + 1, '0%db' % N)]
    k, halted = runrounds(x0, R)
    if halted is None: continue
    x = x0; prev = [0]
    for j in range(k + (1 if halted else 0)):
        y = nxt(x)
        tab[feats(x, y, prev)][1 if (halted and j == k) else 0] += 1
        prev = x; x = y
mixed = 0
for f in sorted(tab):
    a, b = tab[f]
    if a and b: mixed += 1
    if b: print(f, 'halt' if not a else 'MIXED %d/%d' % (b, a + b))
print('feature tuples', len(tab), 'mixed', mixed)
