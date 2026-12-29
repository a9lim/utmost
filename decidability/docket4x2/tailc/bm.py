import sys, pickle, collections
from fractions import Fraction
def bm(s):
    """Berlekamp-Massey over Q: shortest linear recurrence"""
    s = [Fraction(x) for x in s]
    C = [Fraction(1)]; B = [Fraction(1)]; L = 0; m = 1; b = Fraction(1)
    for n in range(len(s)):
        d = s[n] + sum(C[i] * s[n - i] for i in range(1, L + 1))
        if d == 0: m += 1; continue
        T = C[:]; coef = d / b
        C = C + [Fraction(0)] * (len(B) + m - len(C))
        for i in range(len(B)): C[i + m] -= coef * B[i]
        if 2 * L <= n: L = n + 1 - L; B = T; b = d; m = 1
        else: m += 1
    return L, C
from cex import exact_c
spec, side, L0 = sys.argv[1], sys.argv[2], int(sys.argv[3])
S = exact_c(spec, side, L0)
c = collections.Counter(len(t) for t in S)
seq = [c[k] for k in range(1, L0 - 1)]
for start in (0, 4, 8):
    Lr, C = bm(seq[start:])
    print('from', start + 1, 'order', Lr, 'of', len(seq) - start, [str(x) for x in C[:Lr + 1]])
