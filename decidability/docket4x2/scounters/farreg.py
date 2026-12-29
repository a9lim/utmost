"""What a left visit leaves past the original word's end (4x2-scounters.md section 4).
For random tails (no 00) of n cells, record the cells from n - K on (the last K cells of the word
and everything past it) at every dn turn whose turning cell lies past n - K, and count the
distinct strings. usage: farreg.py SPEC Q n K samples"""
import sys, random, collections
from lexprobe import table
spec, q0, n, K, S = sys.argv[1], 'ABCD'.index(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
T = table(spec, 'L')
random.seed(1)
seen = collections.Counter(); grow = collections.Counter()
for _ in range(S):
    w = []
    while len(w) < n:
        x = random.randint(0, 1)
        if x == 0 and w and w[-1] == 0: x = 1
        w.append(x)
    w[-1] = 1
    t = w + [0] * 200; p = 0; q = q0; last = None; ext = n
    for st in range(10 ** 6):
        a = T[(q, t[p])]
        if a is None: break
        x, d, q2 = a; t[p] = x
        if last == 1 and d == -1 and p >= n - K:
            s = ''.join(map(str, t[n - K:max(ext, p + 1)]))
            seen[s.rstrip('0')] += 1
        if x == 1 and p >= ext:
            ext = p + 1; grow[''.join(map(str, t[n - K:ext]))] += 1
        last = d; p += d; q = q2
        if p < 0: break
print('distinct far strings at dn turns', len(seen))
for s, c in seen.most_common(25): print('  ', s, c)
print('at growth events', len(grow))
for s, c in grow.most_common(25): print('  ', s, c)
