"""Is an isolated object (in ether) the same as a reference object?
Compare space-time windows: object 1 seen at time t over +-R cells around
a defect, object 2 at times t2 in a range and shifts dx in a range."""
from r110 import *

def evolve_rows(r, T):
    W = len(r); x = from_str(r); mask = (1 << W) - 1; out = []
    for t in range(T + 1):
        out.append(to_str(x, W)); x = step(x, mask)
    return out

def window(row, c, R):
    return row[c - R:c + R]

def same(rows1, t1, c1, rows2, t2lo, t2hi, c2, R=30, span=40):
    """True (t2, dx) if rows1[t1][c1-R:c1+R] == rows2[t2][c2+dx-R : ...] and
    the same holds for the next 6 steps (moving both at the same offsets)."""
    for t2 in range(t2lo, t2hi):
        for dx in range(-span, span + 1):
            ok = True
            for k in range(7):
                if window(rows1[t1 + k], c1, R) != window(rows2[t2 + k], c2 + dx, R):
                    ok = False; break
            if ok:
                return (t2, dx)
    return None
