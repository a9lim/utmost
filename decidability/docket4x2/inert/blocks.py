# H(R) = A(1R) on block words R = B(2j1) B(2j2) ... B(2jm), B(k) = 1^k 0 0 1.
import sys, itertools, re
import a4
from a4 import A
a4.CAP[0] = 300
def Bw(js): return ''.join('1'*(2*j) + '001' for j in js)
def blockparse(w):
    # parse w as  prefix + B(k1) B(k2) ... ; return list of k's for a maximal block suffix
    out = []
    m = re.fullmatch(r'((?:1*001)*)', w)
    if m:
        return [len(x) for x in re.findall(r'(1*)001', w)]
    return None
def show(r):
    if isinstance(r, str): return r
    q, u = r
    # try: u = P + B-list
    for i in range(len(u) + 1):
        bl = blockparse(u[i:])
        if bl is not None and (i == 0 or True):
            return '%s %s|%s' % (q, u[:i], bl)
    return q + ' ' + u
def main():
    M = int(sys.argv[1]); J = int(sys.argv[2])
    for m in range(1, M+1):
        for js in itertools.product(range(0, J+1), repeat=m):
            R = Bw(js)
            print([2*j for j in js], '->', show(A('1' + R)))
a4.run(main)
