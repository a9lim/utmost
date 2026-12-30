import sys, itertools, math
exec(open('r21.py').read().split('for n in range(0, 7)')[0])
phi = (1 + 5 ** .5) / 2
bases = {'2': 2, '-2': -2, 'phi': phi, '-phi': -phi, '1/2': .5, '3': 3, '-3': -3, 'sqrt2': 2**.5, '-sqrt2': -2**.5}
from collections import defaultdict
res = {X: {b: set() for b in bases} for X in 'ABD'}
for n in range(0, 11):
    for bits in itertools.product('01', repeat=n):
        v = ''.join(bits)
        for X in 'ABD':
            r = E(X, v)
            if r is None: continue
            for bn, b in bases.items():
                val = lambda u: sum(int(c) * b ** i for i, c in enumerate(u))
                res[X][bn].add((r[0], round(val(r[1]) - val(v), 6)))
for X in 'ABD':
    for bn in bases:
        s = res[X][bn]
        print(X, bn, len(s), sorted(s)[:6])
