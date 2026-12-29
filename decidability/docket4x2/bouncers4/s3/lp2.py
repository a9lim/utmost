import itertools, sys, random
import numpy as np
from scipy.optimize import linprog
from frec import strip
from ties import vcase
from orbit import split
from lp import runs

def basic(V):
    rs = runs(V)
    first = rs[0][1]
    ones = [L for s, L in rs[1:] if s == 1]
    zr = [L for s, L in rs if s == 0]
    return {
        'len': len(V), 'first': first, 'n1': sum(1 for L in ones if L == 1),
        'nruns': len(ones), 'odd': sum(1 for L in ones if L % 2), 'even': sum(1 for L in ones if L % 2 == 0),
        'zeros': V.count(0), 'z2': sum(L - 1 for L in zr), 'firstodd': first % 2,
        'first4': first % 4, 'last1': 1 if (ones and ones[-1] == 1) else 0,
        'mod4_1': sum(1 for L in ones if L % 4 == 1), 'mod4_3': sum(1 for L in ones if L % 4 == 3),
        'mod4_0': sum(1 for L in ones if L % 4 == 0), 'mod4_2': sum(1 for L in ones if L % 4 == 2),
    }

def pairs(N, rand=0, lo=10, hi=40):
    out = []
    def add(V):
        if strip(V) != V or V == [1, 1, 1]: return
        kind, V2 = vcase(V)
        if V2 is None: return
        k, V3 = split(V2)
        out.append((V, V3))
    for n in range(N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            add([1, 1, 1] + list(bits))
    random.seed(1)
    for _ in range(rand):
        add([1, 1, 1] + [random.randint(0, 1) for _ in range(random.randint(lo, hi))] + [1])
    return out

def fit(P, names):
    A = np.array([[basic(W)[n] - basic(V)[n] for n in names] for V, W in P], dtype=float)
    res = linprog(np.ones(len(names)), A_ub=A, b_ub=-np.ones(len(P)), bounds=[(None, None)] * len(names), method='highs')
    return res

if __name__ == '__main__':
    P = pairs(int(sys.argv[1]))
    import itertools as it
    allf = ['len', 'first', 'n1', 'nruns', 'odd', 'zeros', 'z2', 'firstodd', 'last1', 'mod4_1', 'mod4_3', 'mod4_0', 'mod4_2']
    for r in (2, 3, 4):
        for names in it.combinations(allf, r):
            if 'len' not in names: continue
            res = fit(P, list(names))
            if res.status == 0:
                print(names, np.round(res.x, 3))
