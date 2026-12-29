#!/usr/bin/env python3
"""lean2a.py LEANFILE OUT: the closed set and exempt set of an `utmost rank --exempt --lean` module
as plain text for fprod.c: `m n kL kR`, dL (kL*n), dR (kR*n), N bits, E bits (kL*m*n*kR each,
index ((a*m+q)*n+s)*kR+b)."""
import re, sys
s = open(sys.argv[1]).read()
t = re.search(r'Mitm\.ofTables (\d+) (\d+) (\d+) (\d+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]\s*(0x[0-9a-f]+|\d+)', s)
m, n, kL, kR = map(int, t.group(1, 2, 3, 4))
dL = [int(x) for x in t.group(5).split(',')]
dR = [int(x) for x in t.group(6).split(',')]
N = int(t.group(7), 0)
e = re.search(r'marksOfBits (\d+) (\d+) (\d+) (0x[0-9a-f]+|\d+)', s)
E = int(e.group(4), 0)
assert int(e.group(3)) == kR
tot = kL * m * n * kR
with open(sys.argv[2], 'w') as f:
    f.write('%d %d %d %d\n' % (m, n, kL, kR))
    f.write(' '.join(map(str, dL)) + '\n')
    f.write(' '.join(map(str, dR)) + '\n')
    f.write(''.join('1' if N >> i & 1 else '0' for i in range(tot)) + '\n')
    f.write(''.join('1' if E >> i & 1 else '0' for i in range(tot)) + '\n')
print(m, n, kL, kR, bin(N).count('1'), bin(E).count('1'))
