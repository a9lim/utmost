# Near prefixes P with A(P X) = (q', P' u) whenever A(X) = (q, u), over all X to LX cells; P to LP.
import sys, itertools
import a4
from a4 import A
def words(n): return (''.join(p) for p in itertools.product('01', repeat=n))
LP = int(sys.argv[1]); LX = int(sys.argv[2])
def main():
    Xs = [x for l in range(1, LX+1) for x in words(l) if x[-1] == '1']
    R = [(x, A(x)) for x in Xs]
    R = [(x, r) for x, r in R if not isinstance(r, str)]
    found = 0
    for lp in range(1, LP+1):
        for P in words(lp):
            if set(P) == {'0'}: continue
            ok = True; nfail = 0
            for x, (q, u) in R:
                s = A(P + x)
                if isinstance(s, str) or not s[1].endswith(u):
                    nfail += 1
                    if nfail > len(R) // 20: ok = False; break
            if ok: print(P, nfail, len(R)); found += 1
    print('found', found)
a4.run(main)
