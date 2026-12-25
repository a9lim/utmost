"""Print Nerode classes (from span<=8 data) for the machines that look regular."""
import sys
from nerode import load, words
name = sys.argv[1]
H = load(name, 8)
A = 3  # word length
E = 3  # experiment length
def rows(side):
    us = words(3, A); rs = words(3, E)
    cls = {}
    for u in us:
        row = tuple(H[(q, u, s, r) if side == 'left' else (q, r, s, u)] > 0
                    for q in range(2) for s in range(3) for r in rs)
        cls.setdefault(row, []).append(u)
    return cls
for side in ('left', 'right'):
    cls = rows(side)
    print(f'{name} {side} classes (words nearest-first):')
    for i, (row, us) in enumerate(cls.items()):
        print(f'  class {i}: ' + ' '.join(''.join(map(str, u)) or 'e' for u in us))
# outcome table by (left class rep, q, s, right class rep)
lc = list(rows('left').values()); rc = list(rows('right').values())
print('outcome table: rows = left class, cols = (q,s) x right class; H = halts')
print('            ' + ' '.join(f'{"AB"[q]}{s}/r{j}' for q in range(2) for s in range(3) for j in range(len(rc))))
for i, us in enumerate(lc):
    u = us[0]
    print(f'  left c{i}:   ' + ' '.join(('  H  ' if H[(q, u, s, rs[0])] > 0 else '  .  ') for q in range(2) for s in range(3) for rs in rc))
