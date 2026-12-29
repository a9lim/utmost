"""M5's D as a map on S-ranks, in Zeckendorf digits of the rank (4x2-scounters.md section 6).
usage: m5zeck.py R0 R1 [offset]   prints rank r (as r + offset in Zeckendorf), type, D's rank."""
import sys
from m5chain import D
R0, R1 = int(sys.argv[1]), int(sys.argv[2]); off = int(sys.argv[3]) if len(sys.argv) > 3 else 0
Sv = [v for v in range(1, 1 << 24) if '00' not in bin(v)[2:]]
rank = {v: i + 1 for i, v in enumerate(Sv)}
def word(v): return tuple((v >> i) & 1 for i in range(v.bit_length()))
def val(w): return sum(b << i for i, b in enumerate(w))
FIB = [1, 2]
while FIB[-1] < 10 ** 9: FIB.append(FIB[-1] + FIB[-2])
def zeck(n):
    s = ''
    for f in reversed(FIB):
        if f <= n: s += '1'; n -= f
        else: s += '0'
    return s.lstrip('0') or '0'
W = len(zeck(R1 + off + 10 ** 4))
for r in range(R0, R1 + 1):
    v = Sv[r - 1]; t, u = D(word(v))
    if t == 'H': print('%6d %*s H' % (r, W, zeck(r + off))); continue
    r2 = rank[val(u)]
    print('%6d %*s %s %*s  %+d' % (r, W, zeck(r + off), t, W, zeck(r2 + off), r2 - r))
