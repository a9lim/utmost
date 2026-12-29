import sys
from cg import *

def cap(c, E, P=6):
    return c if c <= E else E + 1 + ((c - E - 1) % P)

def right_aut(EL, EP, PM, LM=6, G=5, restmem=0):
    def step(st, x):
        if st is None:
            return None if x == 0 else ('L', 1)
        k = st[0]
        if k == 'L':
            if x == 1: return ('L', cap(st[1] + 1, EL, LM))
            return ('g1', st[1], 1)
        if k == 'g1':
            if x == 0: return ('g1', st[1], min(st[2] + 1, G))
            return ('P', st[1], st[2], 1)
        if k == 'P':
            if x == 1: return ('P', st[1], st[2], cap(st[3] + 1, EP, PM))
            return ('R', st[1], st[2], st[3], ())
        if k == 'R':
            mem = (st[4] + (x,))[-restmem:] if restmem else ()
            return ('R', st[1], st[2], st[3], mem)
    return None, step

def left_aut(EZ, K, ZM=6):
    def step(st, x):
        if st is None:
            if x == 0: return None
            return (False, 0, (1,))
        f, z, w = st
        if x == 0:
            return (f, cap(z + 1, EZ, ZM), w)
        f2 = f or (z == 0 and w[-1:] == (1,))
        w2 = (w + (0,) * min(z, K) + (1,))[-K:]
        return (f2, 0, w2)
    return None, step

