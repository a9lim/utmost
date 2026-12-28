"""Backward closures of every cyclic program of length 16 with P = 6 or 7
pushes (the only push counts with P < D < 2P).  Finite closure = halting
decided by a finite list."""
import sys, time
from collections import Counter
from backward import closure

def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))

cap = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
N = 16
t0 = time.time()
res = {}
seen = set()
for m in range(1 << N):
    if bin(m).count('1') not in (N - 6, N - 7):   # bits = deletes
        continue
    s = ''.join('D' if (m >> i) & 1 else 'P' for i in range(N))
    c = canon(s)
    if c in seen:
        continue
    seen.add(c)
    prog = [0 if ch == 'P' else 1 for ch in c]
    cl, size, ml = closure(prog, cap)
    res[c] = (cl is not None, size, ml)
for P in (6, 7):
    sub = {k: v for k, v in res.items() if k.count('P') == P}
    fin = [v for v in sub.values() if v[0]]
    exp = [k for k, v in sub.items() if not v[0]]
    print('P', P, 'classes', len(sub), 'finite', len(fin), 'explode', len(exp),
          'max finite size', max(v[1] for v in fin) if fin else None,
          'max finite len', max(v[2] for v in fin) if fin else None)
    print('  exploding:', exp[:12], '...' if len(exp) > 12 else '')
print('time %.0fs' % (time.time() - t0))
