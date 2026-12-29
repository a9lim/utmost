"""What reaches a W wall, for several halting events at once (d63grid's
tests, generalised): D1/D2 at every phase, gap 0..13, five clean wall cuts,
1400 ether cells on the left; A trains of 1..8 at every phase, spacing
0..13; a D behind 1..4 A's; and long rows '1 + junk + ether + wall'
(d63long's), counting events after the first third.
evphys.py [T_long]"""
import sys, os, random
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall')); sys.path.insert(0, os.path.join(HERE, '..', 'engine'))
from lib import compose, SPEC
from d63fast import step, E_at
def trail(x): return (~x & (x + 1)).bit_length() - 1
EV = {
    'eventD': lambda x, y: E_at(x, y),
    'run6': lambda x, y: trail(x) >= 6,
    'g3': lambda x, y: x & 7 == 5 and trail(y) % 3 == 1,
    'g5': lambda x, y: trail(x) >= 4 and trail(x) % 2 == 0,
}
def first(row, T):
    x = int(row, 2) if isinstance(row, str) else row
    out = {k: None for k in EV}
    for t in range(T):
        y = step(x)
        for k, f in EV.items():
            if out[k] is None and f(x, y): out[k] = t
        if all(v is not None for v in out.values()): break
        x = y
    return out
CUTS = [3, 7, 9, 11, 13]
L = ('ether', 0, 1400)
res = {k: Counter() for k in EV}; lag = {k: Counter() for k in EV}
for nm in ('D1', 'D2'):
    for j in range(SPEC[nm][0]):
        for gap in range(14):
            for cut in CUTS:
                row = compose([L, ('g', nm, j, 0), ('wall', cut, 10 + gap)]).lstrip('0')
                f = first(row, 1500)
                for k in EV:
                    res[k][f[k] is not None] += 1
                    if f[k] is not None and f['eventD'] is not None: lag[k][f[k] - f['eventD']] += 1
for k in EV: print('D at a W wall, %-7s fires:' % k, dict(res[k]), ' time minus eventD:', dict(sorted(lag[k].items())), flush=True)
res = {k: Counter() for k in EV}
for kk in range(1, 9):
    for j in range(SPEC['A'][0]):
        for g in range(14):
            for cut in CUTS:
                row = compose([L] + [('g', 'A', j, g)] * kk + [('wall', cut, 20)]).lstrip('0')
                f = first(row, 2000)
                for k in EV: res[k][f[k] is None] += 1
for k in EV: print('A trains, %-7s silent for 2000 steps:' % k, dict(res[k]), flush=True)
res = {k: Counter() for k in EV}
for kk in range(1, 5):
    for g in (0, 3, 7, 10):
        for nm in ('D1', 'D2'):
            for j in range(SPEC[nm][0]):
                for gd in (0, 5, 11):
                    row = compose([L, ('g', nm, j, 0), ('g', 'A', 0, gd)] + [('g', 'A', 0, g)] * (kk - 1) + [('wall', 3, 20)]).lstrip('0')
                    f = first(row, 3500)
                    for k in EV: res[k][f[k] is not None] += 1
for k in EV: print('D behind 1..4 A trains, %-7s fires:' % k, dict(res[k]), flush=True)
T = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
rng = random.Random(1)
late = Counter(); never = Counter(); cnt = Counter()
for sd in range(40):
    junk = ''.join(rng.choice('01') for _ in range(rng.randrange(0, 20)))
    row = ('1' + junk + compose([('ether', rng.randrange(14), rng.choice((42, 70, 140))), ('wall', rng.choice((3, 7, 9, 11, 13)), rng.choice((20, 40)))])).lstrip('0')
    x = int(row, 2); ev = {k: [] for k in EV}
    for t in range(T):
        y = step(x)
        for k, f in EV.items():
            if f(x, y): ev[k].append(t)
        x = y
    for k in EV:
        never[k] += not ev[k]; late[k] += bool(ev[k]) and ev[k][-1] >= T // 3; cnt[k] += len(ev[k])
for k in EV: print('long rows (40, %d steps), %-7s: never %d, still firing after T/3 %d, events %d' % (T, k, never[k], late[k], cnt[k]), flush=True)
