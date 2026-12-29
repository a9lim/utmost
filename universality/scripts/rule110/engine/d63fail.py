"""Where does R110D63 mis-simulate?  Rows = (prefix) + context, for every
context of N cells ending in the wall cell; prefix none, or 70 ether
cells.  Report the fails and the first few failing rows."""
import sys
from collections import Counter
import detsearch as D
from lib import compose
exec(open('d63event.py').read().split("S = D.Search")[0].split('import detsearch as D')[1])
S = D.Search(6, 3, [0, 0, 1], [], 60)
N, H = int(sys.argv[1]), int(sys.argv[2])
eth = compose([('ether', 0, 70), ('wall', 3, 0)])
for pre in ('', eth[:56]):
    fails = []; n = 0
    for c in range(1 << (N - 1)):
        row = (pre + format(c * 2 + 1, '0%db' % N)).lstrip('0')
        rows = D.rows_of(row, H + 2)
        res, x, _ = S.run(t, row, H, rows, None, True)
        n += 1
        if res == 'fail': fails.append((row[-N:], x))
    print('prefix', len(pre), 'contexts', n, 'fails', len(fails), fails[:6])
