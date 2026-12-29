"""Two-glider collisions in ether (no wall in reach).
collide(left, right, j_left, j_right, gap, T) -> list of glider names left to
right after T steps. Usage: python collide.py LEFT RIGHT [T]
enumerates the phases of the right glider and a range of gaps, prints each
distinct outcome with the (j, gap) that gives it."""
import sys
from lib import compose, SPEC
from r110 import step, bits
from classify import gliders


def collide(a, b, ja, jb, gap, T):
    # left end: ether against zeros emits A's that reach 2T/3 in; right end
    # is the wall W, a full T away. Read everything between.
    lead = int(1.3 * T) + 80
    row = compose([('g', a, ja, 0), ('g', b, jb, gap), ('wall', 13, T + 40)], lead=lead)
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    for t in range(T):
        x = step(x, m)
    lo, hi = 30, n - int(0.7 * T) - 60
    return [('/'.join(nm), d) for d, nm, wd in gliders(x, lo, hi)]


if __name__ == '__main__':
    a, b = sys.argv[1], sys.argv[2]
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    pa, pb = SPEC[a][0], SPEC[b][0]
    seen = {}
    for jb in range(pb):
        for gap in range(0, 42):
            out = collide(a, b, 0, jb, gap, T)
            names = tuple(n for n, d in out)
            seen.setdefault(names, []).append((jb, gap))
    for k, v in sorted(seen.items(), key=lambda kv: -len(kv[1])):
        print(f"{a}+{b} -> {list(k)}  x{len(v)}  e.g. {v[:4]}")
