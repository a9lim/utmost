from tm import *
from grid import grid
T = parse(MACHINES['M3'])
for k in range(1, 9):
    r = run(T, 'B:1' + '0' * k + '[1]', cap=10**7)
    tape = r[3]; nz = [p for p, v in tape.items() if v]
    print(k, r[0], r[1], 'final span', max(nz) - min(nz) + 1, 'ones', sum(1 for v in tape.values() if v == 1), 'twos', sum(1 for v in tape.values() if v == 2))
