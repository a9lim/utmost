# Segments M that are invisible to the visit's state: st(A(P M W)) = st(A(P W)) for all short P, W
import sys, itertools
import a4
from a4 import A
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
LM = int(sys.argv[1]); LP = int(sys.argv[2]); LW = int(sys.argv[3])
def st(r): return r if isinstance(r, str) else r[0]
def main():
    Ps = [x for l in range(0, LP+1) for x in words(l)]
    Ws = [x for l in range(1, LW+1) for x in words(l) if x[-1] == '1']
    for lm in range(1, LM+1):
        for M in words(lm):
            bad = 0; tot = 0
            for P in Ps:
                for W in Ws:
                    tot += 1
                    if st(A(P + M + W)) != st(A(P + W)): bad += 1
            if bad * 50 < tot: print(M, bad, tot)
a4.run(main)
