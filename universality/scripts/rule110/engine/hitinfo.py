"""What a detector has to read to tell a hit from the ether wall W: for each
hit kind and suffix depth k, the shortest window L (consecutive steps of
k-suffixes) that the hit shows and W never does, minimised over the hit's
placements (the detector needs the worst case, so also the maximum)."""
import detsearch as D
from lib import compose, SPEC
def wseq(row, T, k):
    x = int(row, 2); out = []
    for _ in range(T):
        out.append(x & ((1 << k) - 1)); x = D.step(x)
    return out
Wrow = compose([('ether', 0, 140), ('wall', 3, 0)]).lstrip('0')
res = {}
for nm, j, gap, row, t in [h for h in __import__('detsearch').hits_small()]:
    for k in range(2, 9):
        ws = wseq(Wrow, 200, k)[20:]
        hs = wseq(row, t + 60, k)
        best = None
        for L in range(1, 16):
            Wset = set(tuple(ws[i:i + L]) for i in range(len(ws) - L))
            if any(tuple(hs[i:i + L]) not in Wset for i in range(15, len(hs) - L)):
                best = L; break
        res.setdefault((nm, k), []).append(best)
kinds = sorted(set(a for a, _ in res))
print('kind  ' + '  '.join('k=%d' % k for k in range(2, 9)))
for nm in kinds:
    cells = []
    for k in range(2, 9):
        v = res[(nm, k)]
        if None in v: cells.append(' -- ')
        else: cells.append('%d-%d' % (min(v), max(v)))
    print('%-5s ' % nm + '  '.join('%4s' % c for c in cells))
