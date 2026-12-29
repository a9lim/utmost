"""Stationary C gliders parked next to W: python cwall.py [T]
For each C, internal phase j and gap g: result after T steps."""
import sys
from lib import compose
from r110 import step, bits
from classify import wall_bit, ext_phase, gliders
T = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
for name in ['C1', 'C2', 'C3']:
    seen = {}
    for g in range(0, 42):
        for j in range(7):
            row = compose([('g', name, j, 0), ('wall', 13, g)], lead=T + 60)
            n = len(row); x = int(row, 2); m = (1 << (n + 20)) - 1
            w0 = wall_bit(x)
            # distance from the C's right ether margin to the wall
            hist = []
            for t in range(T):
                x = step(x, m); hist.append(x)
            w = wall_bit(x)
            win = lambda y: (y >> w) & ((1 << 120) - 1)
            per = next((p for p in range(1, 400) if all(win(hist[-1 - i]) == win(hist[-1 - i - p]) for i in range(2 * p))), None)
            out = [(d, '/'.join(nm)) for d, nm, wd in gliders(x, w, w + int(T * 0.9)) if d > 120]
            near = [(d, '/'.join(nm)) for d, nm, wd in gliders(x, w, w + 160) if d <= 120]
            key = (per, tuple(nm for d, nm in out), tuple(nm for d, nm in near))
            seen.setdefault(key, []).append((g, j))
    for key, v in seen.items():
        print(name, 'period', key[0], 'emitted', list(key[1]), 'left near wall', list(key[2]), '  (gap,j):', v[:6], '...' if len(v) > 6 else '', len(v))
