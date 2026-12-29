"""Send gliders (comma-separated, left to right, `gap` ether cells apart) at
the wall W (cut phase q) and list what comes out.
Usage: python hit2.py NAMES [T] [gap] [q...]"""
import sys
from lib import compose
from r110 import step, bits
from classify import wall_bit, ext_phase, gliders
names = sys.argv[1].split(',') if sys.argv[1] else []
T = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
gap = int(sys.argv[3]) if len(sys.argv) > 3 else 30
qs = [int(v) for v in sys.argv[4:]] or [13, 11, 9, 7, 3]
def run(names, q, T, gap):
    items = [('g', nm, 0, gap) for nm in names] + [('wall', q, gap)]
    if not names:
        items = [('ether', 0, T + 60)] + items
    row = compose(items, lead=T + 60)
    n = len(row); x = int(row, 2); m = (1 << (n + 20)) - 1
    w0 = wall_bit(x)
    hist = []
    for t in range(T):
        x = step(x, m)
        hist.append(x)
    w = wall_bit(x)
    win = lambda y: (y >> w) & ((1 << 60) - 1)
    settle = next((k + 8 for k in range(T - 8, 0, -1) if win(hist[k - 1]) != win(hist[k + 6])), 0) if T > 20 else None
    ph = ext_phase(x, w)
    g = gliders(x, w, w + int(T * 0.95))
    return w - w0, ph % 2 if ph is not None else None, settle, [(d, '/'.join(nm)) for d, nm, wd in g]
if __name__ == '__main__':
    for q in qs:
        dw, par, settle, out = run(names, q, T, gap)
        print(f"{','.join(names) or '-'} -> W(q={q:2d}): wall moved {dw}, parity {par}, quiet after t~{settle}; out (dist, glider): {out}")
