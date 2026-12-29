import sys as _s, os as _o; _s.path.insert(0, _o.path.join(_o.path.dirname(_o.path.abspath(__file__)), '..'))
"""Abstract fold model of the sibling's recursion.
State q = (U, D): U a tuple over {0,1,2} (unit m-values, nearest first), D None or blank count.
"""
import sys, itertools, functools
sys.setrecursionlimit(100000)
from h6sib import tau as tau_sim, build, prefix, step, parse

class Halt(Exception): pass

def one1(q, s):
    U, D = q
    if D is None: return (U, s)
    if s >= 2: raise Halt
    return (U + (D,), None)

def F(W):
    q = ((), None)
    for m in W: q = OPS[m](q)
    return q

def two(q):
    U, D = q
    if D is None: return (U + (0,), None)
    return one1(F(U + (D,)), 2)

def three(q):
    U, D = q
    if D is None: return one1(F(U + (0,)), 2)
    return one1(one1(F(U + (D,)), 1), 1)

def four(q):
    U, D = q
    if D is None: return one1(one1(F(U + (0,)), 1), 1)
    return two(one1(F(U + (D,)), 1))

OPS = {0: two, 1: three, 2: four}

def tau(q):
    U, D = q
    return one1(F(U + (D or 0,)), 1)

if __name__ == '__main__':
    bad = 0; n = 0
    for L in range(0, 6):
        for U in itertools.product(range(3), repeat=L):
            for D in (None, 1, 2):
                try: a = ('ok', tau((U, D)))
                except Halt: a = ('halt', None)
                b = tau_sim(list(U), D)
                b2 = (b[0], b[1])
                n += 1
                if a != b2:
                    bad += 1
                    if bad < 10: print('MISMATCH', U, D, a, b2)
    print(n, 'checked', bad, 'bad')
