"""Random junk between ether and the wall: does the wall always go quiet?
Seed = ether (left) + random L cells + '1' (the wall cell). After T steps
the window of WIN cells next to the wall is tested for period 7 (quiet W,
possibly with C's parked) or another period (an oscillator or gun).
Usage: python junk.py N L T [seed]"""
import sys, random
from gliders import ether_word
from r110 import step, bits
from classify import wall_bit, gliders
N, L, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
WIN = 300
lead = int(1.4 * T) + 100
stats = {}
odd = []
for k in range(N):
    u = ''.join(rng.choice('01') for _ in range(L)) + '1'
    row = ether_word(rng.randrange(14), lead) + u
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    hist = []
    for t in range(T):
        x = step(x, m)
        if t >= T - 1200:
            hist.append(x & ((1 << WIN) - 1))
    per = next((p for p in range(1, 600) if all(hist[-1 - i] == hist[-1 - i - p] for i in range(p))), None)
    stats[per] = stats.get(per, 0) + 1
    if per != 7:
        odd.append((k, per, u))
print('window periods:', sorted(stats.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))
for k, per, u in odd[:20]:
    print(k, per, u)
