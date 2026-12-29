import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from desc import *
M = '---0LB_1LB0LC_1LA0RD_1RD1RC'
A, B, C, D = range(4)
def mkN(baseL, baseR):
    """baseL(sL) -> Win state of the left base component, baseR likewise."""
    def inN(sL, q, s, sR):
        l = baseL(sL); r = baseR(sR)
        rx = exact(r); lb = l[0] == 'b'
        def ln(j): return near(l, j)
        if q == D and s == 0 and rx == (): return True
        if q == B and s == 0 and lb: return True
        if q == D and s == 0 and ln(2) == (0, 1) and rx == (1,): return True
        if q == C and s == 1 and rx == (1, 0, 0): return True
        if q == B and s == 1 and ln(1) == (1,) and rx == (1, 0): return True
        if q == D and s == 0 and ln(1) == (0,) and rx == (1, 0): return True
        if q == D and s == 1 and ln(3) == (0, 1, 1) and rx == (): return True
        if q == C and s == 0 and ln(3) == (1, 1, 1) and rx == (): return True
        if q == A and s == 1 and ln(2) == (1, 1) and rx == (1,): return True
        return False
    def inE(sL, q, s, sR):
        return s == 0 and exact(baseR(sR)) == ()
    return inN, inE
if __name__ == '__main__':
    KL, JL, KR, JR = map(int, sys.argv[1:5])
    LA = Auto(Win(KL, max(JL, 3))); RA = Auto(Win(max(KR, 3), JR))
    inN, inE = mkN(lambda s: s, lambda s: s)
    check(M, LA, RA, inN, inE)
