import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import sim_cycle, T22, T23
from lp2 import split
from absw import absw, firstdiff
from collections import Counter
spec = T22 if sys.argv[1] == '22' else T23
random.seed(5); cnt = Counter()
for t in range(int(sys.argv[2])):
    n = int(sys.argv[3])
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    for c in range(200):
        G, nb = split(L)
        if G is None: break
        m = sim_cycle(spec, L, R, fuel=200000)
        if m is None or m[0] != 'A': cnt['end ' + str(m[0] if m else None)] += 1; break
        if m[1] != 0: cnt['A on 1'] += 1; break
        L2, R2 = m[2], m[3]
        G2, nb2 = split(L2)
        if G2 is None: cnt['toQ'] += 1; break
        if nb2 > nb: cnt['nb up'] += 1
        if nb2 == nb:
            a, ha = absw(L, R); b, hb = absw(L2, R2)
            fd = firstdiff(a, b)
            cnt['same' if fd is None else ('inc' if fd[1:] == (0, 1) else 'dec')] += 1
            if fd and fd[1:] != (0, 1) and cnt['dec'] < 4:
                from mfut import fmt
                print(fmt(a, ha), '->', fmt(b, hb))
        L, R = L2, R2
print(cnt)
