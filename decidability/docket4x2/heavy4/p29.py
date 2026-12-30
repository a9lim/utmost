#!/usr/bin/env python3
"""p29.py WORD [STATE]: #29 (reflected ---0RB_1LC0RD_0LB1LB_1RB0RA) as a pointer system on B (heavy4).
B@y: f(y)=0 -> f(y)=1, B@y-2; f(y)f(y+1)=10 -> 01, B@y+2; f(y..y+2)=111 -> 000, B@y+3;
110 -> halt; y <= 0 -> exit. Prints each B event."""
import sys
w = sys.argv[1]; st = sys.argv[2] if len(sys.argv) > 2 else 'B'
f = {i + 1: int(c) for i, c in enumerate(w if w != '-' else '')}
g = lambda i: f.get(i, 0)
def show(y):
    hi = max([k for k, v in f.items() if v] + [y, 1])
    return ''.join(('[%d]' % g(i)) if i == y else str(g(i)) for i in range(1, hi + 3))
if st == 'B': y = 1
elif st == 'A':
    if g(1) == 0: print('halt'); sys.exit()
    f[1] = 0; y = 2
elif st == 'D':
    if g(1) == 0: f[1] = 1; y = 2
    else:
        f[1] = 0
        if g(2) == 0: print('halt'); sys.exit()
        f[2] = 0; y = 3
n = 0
while True:
    if y <= 0: print('exit', show(1)); break
    print('%3d B@%-3d %s' % (n, y, show(y))); n += 1
    if g(y) == 0: f[y] = 1; y -= 2
    elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; y += 2
    elif g(y + 2) == 1: f[y] = f[y + 1] = f[y + 2] = 0; y += 3
    else: print('halt'); break
