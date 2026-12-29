import sys
from sim import *
# transformed view t_i = c_i xor (i mod 2); print at each turn
spec = sys.argv[1]; cfg = sys.argv[2]; n = int(sys.argv[3]); lo, hi = int(sys.argv[4]), int(sys.argv[5])
T = parse(spec); q, tape, pos = parse_cfg(cfg)
lastd = None
for t in range(n):
    a = T[(q, tape.get(pos, 0))]
    if a is None: print(t, 'HALT'); break
    d = a[1]
    if d != lastd or len(sys.argv) > 6:
        s = ''.join(('[' if i == pos else '') + ('#' if (tape.get(i,0) ^ (i & 1)) else '.') + (']' if i == pos else '') for i in range(lo, hi))
        print('%5d %s%d %s' % (t, chr(65+q), tape.get(pos,0), s))
    lastd = d
    q, pos = step(T, q, tape, pos)
