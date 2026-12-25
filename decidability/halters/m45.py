"""M4 = 1LA1RB---_1LB2LA0RB and M5 = 1LA---2RB_1LB2LA0RB : halting sets (both regular)."""
import sys
from harness import *
A, B = 0, 1

def r1(R):
    """R in 2* 1 ..."""
    for x in R:
        if x == 1: return True
        if x == 0: return False
    return False

def lclass(L, key):
    """0: no `key` in L; 1: L in 0* key {0,other}* with a single key; 2: otherwise."""
    if key not in L:
        return 0
    i = L.index(key)
    if L.count(key) == 1 and all(x == 0 for x in L[:i]):
        return 1
    return 2

def make_pred(key):
    def pred(cfg):
        q, L, s, R = cfg
        c = lclass(L, key)
        if c == 2:
            return True
        if c == 0:
            return q == A and s == key
        return q == A or s == 1 or (s == 2 and r1(R))
    return pred

pred4 = make_pred(2)
pred5 = make_pred(1)

if __name__ == '__main__':
    lmax = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    check_halting_set('M4', pred4, range(1, lmax + 1), cap_non=100000)
    check_halting_set('M5', pred5, range(1, lmax + 1), cap_non=100000)
