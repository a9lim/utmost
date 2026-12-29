"""Cook's gun with free Ebars to its right (a payload).  The gun's A's cross
them; does each ride at its own fixed distance from the gun (a co-moving
memory)?  Prints, every `every` steps, the gun's position and every
non-A defect right of it as (distance from gun, width).

python3 -I gunarr.py T every j:gap [j:gap ...]      (Ebars, left to right)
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


def build(payload, T, lead=None, tail=None, name='Ebar'):
    gaps = sum(it[1] for it in payload) + 60 * len(payload)
    lead = T + 400 if lead is None else lead
    GW = int(0.7 * T) + 400 if tail is None else tail
    items = [('g', 'gun', 0, 0)]
    for it in payload:
        nm = name
        if len(it) == 3:
            j, g, nm = it
        else:
            j, g = it
        items.append(('g', nm, j, g))
    items.append(('wall', 3, GW))
    row = compose(items, lead=lead)
    return row, lead


def snapshot(x, W, lead, lo, hi):
    """Defects (position in original coordinates, width) in [lo, hi)."""
    Wt = max(W, x.bit_length())
    off = Wt - W
    s = format(x, '0%db' % Wt)
    a0 = max(0, lo + lead + off)
    b0 = min(Wt, hi + lead + off)
    ds, _ = st.defects(s, a0, b0)
    return [(a - off - lead, w) for a, b, pl, pr, w in ds]


def gun_pos(t):
    """The gun moves (77, -20); its left edge starts near 0."""
    return -20 * t / 77


if __name__ == '__main__':
    T, every = int(sys.argv[1]), int(sys.argv[2])
    payload = []
    for a in sys.argv[3:]:
        parts = a.split(':')
        if len(parts) == 3:
            payload.append((int(parts[0]), int(parts[1]), parts[2]))
        else:
            payload.append((int(parts[0]), int(parts[1])))
    span = sum(it[1] for it in payload) + 60 * len(payload) + 600
    row, lead = build(payload, T)
    W = len(row)
    x = int(row, 2)
    for t in range(T + 1):
        if t % every == 0:
            g = gun_pos(t)
            ds = snapshot(x, W, lead, int(g) - 60, int(g) + span)
            # gun: leftmost defect; drop A's (w6) and the gun's own cells
            if ds:
                g0 = round(g)
                rest = [(a - g0, w) for a, w in ds if w != 6 and a - g0 > 80]
                print(t, '|', ' '.join('%d:w%d' % p for p in rest), flush=True)
        x = step(x)
