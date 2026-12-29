import sys, itertools
from collections import Counter
from s4iter import step, trim
from s4blocks import T as simT
N = int(sys.argv[1])
d = Counter(); ex = {}
mism = 0
for n in range(0, N + 1):
    for bits in itertools.product([0, 1], repeat=n):
        if bits and bits[-1] == 0: continue
        r = list(bits)
        s = step(r)
        g = simT(r)
        # compare symbolic and simulated
        if s[0] == 'ok':
            if isinstance(g, str) or trim(g) != trim(s[1]): mism += 1; print('MISMATCH ok', r, s, g)
            k = len(trim(s[1])) - len(trim(r))
            d[k] += 1; ex.setdefault(k, []).append((''.join(map(str, r)), ''.join(map(str, trim(s[1])))))
        else:
            want = 'halt' if s[0] == 'stuck' else 'escape'
            if g != want: mism += 1; print('MISMATCH', s[0], r, g)
print('mismatches', mism); print(sorted(d.items()))
for k in sorted(ex):
    if k >= 0: print(k, ex[k][:10])
