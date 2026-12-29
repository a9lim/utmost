"""Long runs: rows '1' + junk + ether + W wall.  When does R110D63's event E
fire, and does it stop?  For each seed: E times (first few, last), count,
and the wall's s/l string in the last 300 steps."""
import sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose
from d63fast import step, E_at
T = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
quiet = 0
for sd in range(40):
    junk = ''.join(rng.choice('01') for _ in range(rng.randrange(0, 20)))
    row = ('1' + junk + compose([('ether', rng.randrange(14), rng.choice((42, 70, 140))), ('wall', rng.choice((3, 7, 9, 11, 13)), rng.choice((20, 40)))])).lstrip('0')
    x = int(row, 2); ev = []; sl = []
    for t in range(T):
        y = step(x)
        if E_at(x, y): ev.append(t)
        if t >= T - 300:
            e = y & 7
            sl.append('s' if e == 5 else 'l' if e == 1 else '')
        x = y
    last = ev[-1] if ev else None
    if not ev or last < T // 3: quiet += 1
    print('%2d width %3d  E count %4d  first %s  last %s   tail %s' % (sd, len(row), len(ev), ev[:3], last, ''.join(sl)[-40:]))
print('rows with no E in the last two thirds:', quiet, 'of 40')
