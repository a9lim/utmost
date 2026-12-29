import itertools, sys
from frec import F, strip
from orbit import topstep, split
from collections import Counter

def vcase(V):
    r = F(V)
    if r == 'halt': return 'halt', None
    s, M = r
    if s == 'B': return 'i', strip(M[1:])
    r2 = F([1] + M[2:])
    if r2 == 'halt': return 'halt', None
    s2, N = r2
    if s2 == 'D': return 'closed', None
    return 'ii', strip([1, 1, 1, 0] + N[1:])

if __name__ == '__main__':
    N = int(sys.argv[1]); c = Counter(); shown = Counter()    
    for n in range(N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            V = [1] + list(bits)
            if strip(V) != V: continue
            kind, V2 = vcase(V)
            if V2 is None: c[kind] += 1; continue
            k, V3 = split(V2)
            d = len(V3) - len(V)
            ext = len(V2) + 0 - len(V) - (1 if kind == 'i' else -2)  # cells added past the far end
            c[(kind, d, ext)] += 1
            if d >= 0 and shown[(kind, d)] < 12:
                shown[(kind, d)] += 1
                print(kind, d, ''.join(map(str, V)), '->', ''.join(map(str, V2)))
    for k in sorted(c, key=str): print(k, c[k])
    