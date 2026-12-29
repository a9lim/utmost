import sys
from realcyc import *
from realcyc2 import cycles
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
r = []
for K in map(int, sys.argv[4].split(',')):
    E = graph(spec, side, N, K, K)
    if not E: r.append('K%d:-' % K); continue
    np_, ng = cycles(E)
    r.append('K%d:%s' % (K, 'x' if ng else ('0' if np_ else '.')))
print(spec, side, 'N', N, ' '.join(r), flush=True)
