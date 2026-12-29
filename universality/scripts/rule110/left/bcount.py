"""How many canonical As is a defect?  Insert k canonical Bs into the ether
just right of it (each B kills one A), evolve, and read what is left.
python bcount.py STATE [k_max]   (STATE 3 or 4: a front stream object;
'A5' etc.: canonical A^5 built from strings, for comparison)"""
import sys
from attractors import walk
from r110 import *

def insert_bs(r, pos, k):
    """insert k Bs (each followed by 3 copies of EM) at the first EM-phase
    boundary at or after pos."""
    i = pos
    while r[i:i + 14] != EM:
        i += 1
    ins = (B_STR + EM * 3) * k
    return r[:i] + ins + r[i:]

def outcome(r, lo, T=240):
    W = len(r); x = from_str(r); mask = (1 << W) - 1
    for t in range(T):
        x = step(x, mask)
    s = to_str(x, W)
    return [(a, b - a, w) for a, b, _, _, w in defects(s, lo, W - T - 20)]

if __name__ == '__main__':
    which = sys.argv[1]; kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    if which.startswith('A'):
        n = int(which[1:])
        r = EM * 30 + A_STR * n + EM * 60
        obj = 30 * 14
    else:
        st = int(which)
        S, log = walk(3000, 64)[st]
        r = ''.join(str(S[o + 1][0]) for o in range(2500))
        d = defects(r, 0, 2500)
        # pick a stream object deep enough, then cut the row to [obj-600, obj+900]
        a = [a for a, b, pl, pr, w in d if a > 1200][0]
        r = r[a - 600:a + 600]
        obj = 600
    print('object at', obj, 'defects before:', [(a, b - a, w) for a, b, _, _, w in defects(r, obj - 100, obj + 100)])
    for k in range(kmax + 1):
        rr = insert_bs(r, obj + 30, k)
        res = [x for x in outcome(rr, obj - 300) if obj + 60 < x[0] < obj + 400]
        print(k, 'Bs ->', res[:8])
