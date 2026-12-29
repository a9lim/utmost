"""Exhaustive check, rows of up to N cells ending in 1 (ints, bit 0 = wall):
E6(x) <=> E3(next(next(x)))   (E6: row ends 1^6, E3: row ends 00011),
E3(x) => eventD(x)  (d63fast.E_at),  and eventD(x) & !E3(x) cases listed."""
import sys
sys.path[:0] = ['../engine']
from d63fast import step, E_at
N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
bad = 0; extra = 0
for x in range(1, 1 << N, 2):
    y = step(x); z = step(y)
    if ((x & 63) == 63) != ((z & 31) == 3): bad += 1
    e3 = (x & 31) == 3; ed = E_at(x, y)
    if e3 and not ed: bad += 1
    if ed and not e3: extra += 1
print('N', N, 'violations', bad, 'eventD without E3', extra)
