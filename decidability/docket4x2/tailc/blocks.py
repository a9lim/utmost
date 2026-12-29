import sys
from tc import tails
spec, side, N, Lmax, pre, B = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], int(sys.argv[6])
T, lent, ts = tails(spec, side, N, 60)
for t in sorted(ts, key=lambda t: (len(t), t)):
    if len(t) > Lmax: break
    s = ''.join(map(str, reversed(t)))
    if not s.startswith(pre): print('   ', s); continue
    r = s[len(pre):]
    print('%3d %s %s' % (len(s), pre, ' '.join(r[i:i+B] for i in range(0, len(r), B))))
