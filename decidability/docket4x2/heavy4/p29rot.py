#!/usr/bin/env python3
"""p29rot.py WORD STATE: #29 (reflected) in the rotor picture (heavy4). Cells pair up from the
pointer's parity: pair j = (T_j, O_j), digit T + 2 O. A visit adds 1 to the pointer's digit and
moves left (new digit 1 or 3) or right (new digit 2); a visit to digit 3 switches the pairing
(c, when the next pair's T is 1) or halts. Prints the digit string at each switch."""
import sys
w, st = sys.argv[1], sys.argv[2]
f = {i + 1: int(c) for i, c in enumerate(w)}; g = lambda i: f.get(i, 0)
if st == 'B': y = 1
elif st == 'A':
    if g(1) == 0: print('halt'); sys.exit()
    f[1] = 0; y = 2
else:
    if g(1) == 0: f[1] = 1; y = 2
    else:
        f[1] = 0
        if g(2) == 0: print('halt'); sys.exit()
        f[2] = 0; y = 3
def digits(y):
    hi = max([k for k, v in f.items() if v] + [y]) + 2
    s0 = y % 2 if y % 2 else 2          # first T cell >= 1 with T's parity
    out = ('[%d]' % g(1)) if s0 == 2 else ''
    for x in range(s0, hi, 2):
        d = str(g(x) + 2 * g(x + 1))
        out += ('<%s>' % d) if x == y else d
    return out
print('start', digits(y))
n = 0
while True:
    if y <= 0: print('exit', digits(1 if y % 2 else 2)); break
    if g(y) == 0: f[y] = 1; y -= 2
    elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; y += 2
    elif g(y + 2) == 1:
        print('sw at', y, digits(y)); f[y] = f[y + 1] = f[y + 2] = 0; y += 3
        print('   ->  ', digits(y))
    else: print('halt', digits(y)); break
    n += 1
