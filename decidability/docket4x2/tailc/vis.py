import sys
from tc import tails
import extcert as E
spec, side = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]); Lmax = int(sys.argv[4])
T, lent, ts = tails(spec, side, N)
S = set(ts)
for t in sorted(ts, key=lambda t: (len(t), t)):
    if len(t) > Lmax: break
    outs = []
    for q in lent:
        r, v = E.run_visit(T, t, q, 200000)
        outs.append('%s->%s %s' % ('ABCD'[q], r if isinstance(r, str) else 'ABCD'[r], ''.join(map(str, reversed(v))) if v is not None else ''))
    print('%-24s | %s' % (''.join(map(str, reversed(t))), ' | '.join(outs)))
