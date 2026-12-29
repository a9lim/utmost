"""A gadget fed by the front's stream: is it periodic, how fast does it
move, what does it emit?

The gadget is a chain of gliders placed in the ether ahead of a front in
STATE (3 or 4).  After T steps: the gadget is located as the first defect,
from the left, that does not move with the stream; its period is the least
symmetry (dt, dx) = a (3, 2) + b (32, -32) of the stream under which a
window of +-R cells around it repeats, at two different times; the output is
the list of widths of the A-speed defects to its right within one spatial
period of the output (the output's own spacing being the stream's
symmetry seen from the moving gadget).

python gadget.py STATE 'G1@d1,G2@d2,...' [T] [R]
"""
import sys
from chain import build_chain, parse
from r110 import *
from probe import classify


def analyse(state, specs, T=6000, R=80, D=700):
    row, pos = build_chain(state, D, specs, 2 * T + 400)
    pad = T + 20
    s = '0' * pad + row + '0' * 20
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    rows = []
    for t in range(T + 1):
        rows.append(to_str(x, W)); x = step(x, mask)
    t0 = T - 2400
    lo = max(pad, pad + pos[0] - int(0.35 * t0) - 100)
    out = [o for o in classify(rows, t0, 30, lo, W - t0 - 40) if o[0] > lo + 60]
    # first non-stream defect after the stream objects
    g = None
    for a, w, n in out:
        if n != 'A' or w != 2:
            g = (a, w, n)
            break
    if g is None:
        return {'status': 'no gadget left (destroyed or passed through)'}
    c = g[0]
    for b in range(1, 60):
        best = None
        for a in range(-200, 800):
            dt, dx = 3 * a + 32 * b, 2 * a - 32 * b
            if not (0 < dt <= 2200):
                continue
            if all(rows[tt + dt][c + dx + (tt - t0) * 0 - R:c + dx + R] == rows[tt][c - R:c + R]
                   for tt in (t0,)) and \
               rows[t0 + 7 + dt][c + dx - R:c + dx + R] == rows[t0 + 7][c - R:c + R]:
                if best is None or dt < best[0]:
                    best = (dt, dx, a, b)
        if best:
            dt, dx, a, b = best
            # output: A-speed defects right of the gadget, over one output period in space
            span = round(2 / 3 * dt - dx)     # spacing between successive emissions, cells
            outs = [(p - c, w, n) for p, w, n in out if p > c + 20 and p < c + 20 + 3 * span]
            return {'status': 'periodic', 'period': (dt, dx), 'objects_in': b,
                    'velocity': dx / dt, 'output_span_cells': span,
                    'gadget_width': g[1], 'outputs_3_periods': outs}
    return {'status': 'no period found', 'gadget': g,
            'around': [(p - c, w, n) for p, w, n in out if abs(p - c) < 600]}


if __name__ == '__main__':
    st = int(sys.argv[1]); specs = parse(sys.argv[2])
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
    R = int(sys.argv[4]) if len(sys.argv) > 4 else 80
    res = analyse(st, specs, T, R)
    for k, v in res.items():
        print(k, ':', v)
