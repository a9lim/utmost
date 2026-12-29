"""#5: check Phi = W1(g1) + sum_{i>=2} W(g_i) falls at every visit on random words.
pot5.py N LEN [W1 rule]. Few lane."""
import random, sys
from pass5 import onepass, gaps
def W(g):
    return {0: 2, 1: 1, 2: 1}.get(g, 0)
def W1(g):
    if g == 2: return 1
    if g == 3: return 2
    if g >= 6 and g % 3 == 0: return 1
    return 0
def phi(gs):
    return (W1(gs[0]) if gs else 0) + sum(W(g) for g in gs[1:])
N, LEN = int(sys.argv[1]), int(sys.argv[2])
random.seed(7)
bad = 0; tot = 0
for _ in range(N):
    p = random.choice([0.2, 0.35, 0.5, 0.65])
    r = ''.join('1' if random.random() < p else '0' for _ in range(LEN)) + '1'
    while True:
        o, nr, sh, t = onepass(r + '000', 200000)
        if o != 'ret':
            break
        a, b = gaps(r), gaps(nr)
        tot += 1
        if phi(b) > phi(a) - 1:
            bad += 1
            if bad <= 8:
                print('FAIL', a[:8], '->', b[:8], phi(a), phi(b))
        r = nr
print(tot, 'visits', bad, 'failures')
