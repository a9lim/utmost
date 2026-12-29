import sys, itertools
import a4
from a4 import A
a4.CAP[0] = 3000
LC = int(sys.argv[1]); N = int(sys.argv[2]); spec = sys.argv[3]
def st(r): return r if isinstance(r, str) else r[0]
def main():
    C = [''.join(c) for l in range(0, LC+1) for c in itertools.product('01', repeat=l)]
    ids = {}; seq = []
    for a in range(N):
        T = eval(spec).rstrip('0')
        s = tuple(st(A(x + T)) for x in C)
        if s not in ids: ids[s] = len(ids)
        seq.append(ids[s])
    print(len(ids), seq)
a4.run(main)
