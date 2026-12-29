import sys
from exact import exact_tails
import extcert as E
spec, side, L, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
T, lent, S, sh, unk = exact_tails(spec, side, L)
for t in sorted(S, key=lambda t: (len(t), tuple(reversed(t)))):
    if lo <= len(t) <= hi:
        outs = []
        if len(sys.argv) > 6:
            for q in lent:
                r, v = E.run_visit(T, t, q, 200000)
                outs.append('%s->%s %s' % ('ABCD'[q], r if isinstance(r, str) else 'ABCD'[r], ''.join(map(str, reversed(v))) if v is not None else ''))
        print('%2d %-26s %s' % (len(t), ''.join(map(str, reversed(t))), ' | '.join(outs)))
