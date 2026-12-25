import itertools
from nerode import load, words
from tm import *
H = load('W42', 8)
def table(side, lmax=8):
    print(f'W42 {side} words: #classes; rows word length<=a, cols experiment length<=b')
    for a in range(lmax):
        row = []
        for b in range(lmax - a):
            us = words(2, a); rs = words(2, b)
            rows = set()
            for u in us:
                rows.add(tuple(H[(q, u, s, r) if side == 'left' else (q, r, s, u)] > 0
                               for q in range(4) for s in range(2) for r in rs))
            row.append(len(rows))
        print(f'  a={a}: ' + ' '.join(f'{x:<4d}' for x in row))
table('left'); table('right')
T = parse(MACHINES['W42'])
for k in range(2, 8):
    r = run(T, 'B:[0]' + '1' * k + '01', cap=10**8)
    tape = r[3]; nz = [p for p, v in tape.items() if v]
    print('B:[0]1^%d 01' % k, r[0], r[1], 'final nonzero span', (max(nz) - min(nz) + 1) if nz else 0)
