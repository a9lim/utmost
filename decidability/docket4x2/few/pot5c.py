"""#5: test clean potentials over visits (target with first gap = 1 mod 3 counts as 0).
pot5c.py LEN N RLEN. Few lane."""
import itertools, random, sys
from pass5 import onepass, gaps
L, N, RL = map(int, sys.argv[1:4])
trans = set()
def chain(r):
    for _ in range(100):
        o, nr, sh, t = onepass(r + '000', 400000)
        if o != 'ret': return
        trans.add((tuple(gaps(r)), tuple(gaps(nr))))
        r = nr.rstrip('0')
for n in range(L + 1):
    for bits in itertools.product('01', repeat=n):
        r = ''.join(bits)
        if not r or r[-1] == '1': chain(r)
random.seed(5)
for _ in range(N):
    p = random.choice([0.05, 0.1, 0.2, 0.35, 0.5, 0.65])
    chain(''.join('1' if random.random() < p else '0' for _ in range(RL)) + '1')
cands = {
    'ones': lambda gs: len(gs),
    'ones+g//3': lambda gs: sum(1 + g // 3 for g in gs),
    'ones+(g+1)//3': lambda gs: sum(1 + (g + 1) // 3 for g in gs),
    'ones+(g+2)//3': lambda gs: sum(1 + (g + 2) // 3 for g in gs),
    '2ones+g//3': lambda gs: sum(2 + g // 3 for g in gs),
    'ones+g//4': lambda gs: sum(1 + g // 4 for g in gs),
    'ones+g//2': lambda gs: sum(1 + g // 2 for g in gs),
    '3ones+g': lambda gs: sum(3 + g for g in gs),
    'cells': lambda gs: sum(1 + g for g in gs),
}
print(len(trans), 'visits')
for name, f in cands.items():
    fails = [(a, c) for a, c in trans if not (c and c[0] % 3 == 1) and f(c) >= f(a)]
    print(f'{name:16s} fails {len(fails)}', fails[:3])
