"""The front's stream against a chain of gliders.
python chain.py STATE 'G1@d1,G2@d2,...' T [times]   (d = cells after the
end of the attractor window, gliders inserted left to right; G may be a
GLIDERS name or a raw word).  Prints defects (pos relative to the first
glider, width, speed) at the given times, right of the stream."""
import sys
from attractors import walk
from r110 import *
from probe import classify

def build_chain(state, D, specs, L):
    S, log = walk(D + 2, 64)[state]
    r = ''.join(str(S[o + 1][0]) for o in range(D))
    ph = phases(r, D - 60, D)
    p = [x for x in ph[D - 60:D - 13] if x is not None][-1]
    row = r + ''.join(ES[(k - p) % 14] for k in range(D, D + L))
    pos = []
    shift = 0
    for name, d in specs:
        g = GLIDERS.get(name, name)
        i = D + d + shift
        while row[i:i + 14] != ES:
            i += 1
        row = row[:i] + g + row[i:]
        shift += len(g)
        pos.append(i)
    return row, pos

def parse(spec):
    out = []
    for item in spec.split(','):
        n, d = item.split('@')
        out.append((n, int(d)))
    return out

def run(state, specs, T, times, D=700, verbose=True):
    row, pos = build_chain(state, D, specs, 2 * T + 400)
    pad = T + 20
    s = '0' * pad + row + '0' * 20
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    keep = set()
    for t in times: keep |= {t, t - 30}
    rows = {}
    for t in range(max(times) + 1):
        if t in keep: rows[t] = to_str(x, W)
        x = step(x, mask)
    res = {}
    for t in times:
        out = classify(rows, t, 30, pad + D - 100, W - t - 40)
        out = [(a - pad - pos[0], w, n) for a, w, n in out if a - pad - pos[0] > -400]
        res[t] = out
        if verbose: print('t', t, out[:24])
    return res

if __name__ == '__main__':
    st = int(sys.argv[1]); specs = parse(sys.argv[2]); T = int(sys.argv[3])
    times = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [T]
    run(st, specs, T, times)
