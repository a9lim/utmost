"""The front's stream against one glider.

Row at t = 0: zeros | the front in STATE (its eventual pattern, depths
0..D) | ether continuing it | glider g inserted DIST cells further | ether.
Run T steps and list the defects right of depth D - 100 with their speeds,
at several times, so one sees what each stream object does to g.
python probe.py STATE GLIDER DIST T [times]"""
import sys
from attractors import walk
from r110 import *
from cleancap import SPEEDS

def build(state, D, g, dist, L):
    S, log = walk(D + 2, 64)[state]
    r = ''.join(str(S[o + 1][0]) for o in range(D))
    ph = phases(r, D - 60, D)
    p = [x for x in ph[D - 60:D - 13] if x is not None][-1]
    # continue: cell k (absolute) = E[(k - p) % 14]
    cont = ''.join(ES[(k - p) % 14] for k in range(D, D + L))
    row = r + cont
    if g:
        i = D + dist
        while row[i:i + 14] != ES:
            i += 1
        row = row[:i] + g + row[i:]
    return row, i if g else D + dist

def classify(rows, t, dt, lo, hi):
    d1 = defects(rows[t], lo, hi); d0 = defects(rows[t - dt], lo, hi)
    out = []
    for a, b, pl, pr, w in d1:
        best = None
        for name, v in SPEEDS.items():
            pred = a - v * dt
            for a0, b0, _, _, w0 in d0:
                if w0 == w and abs(a0 - pred) <= 3 and (best is None or abs(a0 - pred) < best[1]):
                    best = (name, abs(a0 - pred))
        out.append((a, w, best[0] if best else '?'))
    return out

if __name__ == '__main__':
    st = int(sys.argv[1]); g = sys.argv[2]; dist = int(sys.argv[3]); T = int(sys.argv[4])
    times = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else [T]
    D = 700
    gw = GLIDERS.get(g, g if set(g) <= {'0', '1'} else '')
    row, gpos = build(st, D, gw, dist, 2 * T + 400)
    pad = T + 20
    s = '0' * pad + row + '0' * 20
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    keep = set()
    for t in times: keep |= {t, t - 30}
    rows = {}
    for t in range(max(times) + 1):
        if t in keep: rows[t] = to_str(x, W)
        x = step(x, mask)
    for t in times:
        out = classify(rows, t, 30, pad + D - 100, W - t - 40)
        print('t', t, [(a - pad - gpos, w, n) for a, w, n in out if a - pad - gpos > -150][:16])
