import sys, itertools
from collections import Counter
from s4iter import step, trim
def parse_end(r):
    """Greedy full parse; returns (kind, index) where kind is 'stuck' (index = start of the bad remainder),
    'blank' (index = where the blanks start after the last token), 'escape' (blanks after a B with no terminal)."""
    R = list(r) + [0] * 12; i = 0; lastT = True
    while True:
        if i >= len(r) and all(x == 0 for x in R[i:]): return ('blank' if lastT else 'escape', i)
        w = R[i:i + 3]
        if w == [0, 0, 0]: i += 3; continue
        if w == [0, 1, 0]: i += 3; lastT = False; continue
        if R[i] == 1:
            a = 0
            while R[i + a] == 1: a += 1
            if i + a + 3 > len(R): R += [0] * 12
            nxt = R[i + a:i + a + 3]
            if nxt[:2] == [0, 0]: i += a + 2; lastT = True; continue
            if nxt == [0, 1, 0]: i += a + 3; lastT = False; continue
            return ('stuck', i)
        return ('stuck', i)
N = int(sys.argv[1])
c = Counter(); bad = []
for n in range(0, N + 1):
    for bits in itertools.product([0, 1], repeat=n):
        if bits and bits[-1] == 0: continue
        r = tuple(bits)
        k, p = parse_end(r)
        s = step(list(r))
        if s[0] != 'ok': c[('settles', k)] += 1; continue
        r2 = trim(s[1]); k2, p2 = parse_end(r2)
        c[(k, k2)] += 1
        if k == 'stuck':
            if not (k2 == 'stuck' and p2 + 1 <= p): bad.append((''.join(map(str, r)), k, p, ''.join(map(str, r2)), k2, p2))
print(c); print(len(bad)); print(bad[:12])
