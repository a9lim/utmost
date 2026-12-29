"""A free Ebar to the right of Cook's gun: the gun's A's cross it and delay
it.  Does it ride at a fixed distance (a co-moving memory) or close in?
Row: front lead, gun, gap, Ebar (phase j), gap, wall.  Prints the defects
(start, width) between the gun and the wall every `every` steps.

python3 -I gunescort.py j gap T every
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
from lib import compose
import st


def step(x):
    return (x ^ (x << 1)) | (x & ~(x >> 1))


def defects_of(x, W):
    s = format(x, '0%db' % W)
    ds, _ = st.defects(s, 0, W)
    return [(a, w) for a, b, pl, pr, w in ds]


if __name__ == '__main__':
    j, gap, T, every = (int(a) for a in sys.argv[1:5])
    GW = int(0.7 * T) + gap + 400
    lead = T + 400
    row = compose([('g', 'gun', 0, 0), ('g', 'Ebar', j, gap), ('wall', 3, GW)], lead=lead)
    W = len(row)
    x = int(row, 2)
    for t in range(T + 1):
        if t % every == 0:
            Wt = max(W, x.bit_length())
            ds = defects_of(x, Wt)
            off = Wt - W            # cells the front has grown
            # original coordinates, gun start at 0; drop the front's region
            ds = [(a - off - lead, w) for a, w in ds]
            ds = [(a, w) for a, w in ds if a > -lead + 0.7 * t + 60 and a < GW - 40]
            g = [a for a, w in ds if w == 9]
            g0 = g[-1] if g else None
            rest = [(a, w) for a, w in ds if g0 is not None and a > g0 and w != 6]
            print(t, 'gun', g0, '|', ' '.join('%d:w%d' % (a - g0, w) for a, w in rest[:10]), flush=True)
        x = step(x)
