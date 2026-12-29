# For periodic families T_n = u^n (+ end), signature of n = states of A(x T_n) over contexts x
import sys, itertools
import a4
from a4 import A
a4.CAP[0] = 600
LC = int(sys.argv[1]); N = int(sys.argv[2])
fams = sys.argv[3:]
def st(r): return r if isinstance(r, str) else r[0]
def main():
    C = [''.join(c) for l in range(0, LC+1) for c in itertools.product('01', repeat=l)]
    for u in fams:
        sigs = []
        for n in range(1, N+1):
            T = (u * n).rstrip('0')
            sigs.append(tuple(st(A(x + T)) for x in C))
        ids = {}; seq = []
        for s in sigs:
            if s not in ids: ids[s] = len(ids)
            seq.append(ids[s])
        print(u, len(ids), seq)
a4.run(main)
