"""Psi on dormant lists: run [3, d1, 1, d2, 1, ..., dk, 1] (the 3 steps once) to closure and read
the dormant list right of the finished 3. Returns (W, final encoded word) or None on halt/cap."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from fast import compress, fstep, expand

def word(x, D):
    e = [x]
    for d in D: e += [d, 1]
    return e

def run_to_end(e, cap=10**6):
    w = compress(e); n = 0
    while n < cap:
        r = fstep(w)
        if r: return (n, expand(w)) if r == 'C' else None
        n += 1
    return None

def live(e, start=1):
    """live dormant values (gap slots) of e from slot index start, with their slot indices"""
    return [(i, v) for i, v in enumerate(e) if i >= start and v != 1]

def H(vals): return sum(v // 2 for v in vals)
