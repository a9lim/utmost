"""Backward closures of random cyclic programs of length 32, by push count
(P = 11..15 are the counts with P < D < 2P)."""
import random, sys
from backward import closure
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 32)
cap = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
for P in range(11, 16):
    fin = exp = 0; worst = 0
    for _ in range(40):
        prog = [0] * P + [1] * (32 - P)
        rng.shuffle(prog)
        cl, size, ml = closure(prog, cap)
        if cl is None:
            exp += 1
        else:
            fin += 1; worst = max(worst, size)
    print('P', P, 'D/P %.2f' % ((32 - P) / P), 'finite', fin, 'over cap', exp, 'largest finite', worst)
