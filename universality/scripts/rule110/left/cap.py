"""What a left cap leaves behind: zeros | prefix | ether(phase).
Runs T steps and lists every defect between the front and the right cut's
light cone, with its lab velocity (matched between T-dt and T by width and
the predicted position for each candidate speed), so right-movers that
would reach a computation placed in the ether show up.
python cap.py T phase prefix [dt]"""
import sys
from front import setup, evolve
from r110 import defects
SPEEDS = {'A': 2/3, 'C': 0.0, 'D': 0.2, 'B': -0.5, 'E': -4/15, 'G': -1/3, 'F': -1/9, 'H': -18/92, 'gun': -20/77}
def analyse(T, phase, prefix, dt=60, verbose=True):
    s, off, trust = setup(T, 'ether:%d' % phase, prefix)
    rows, W = evolve(s, T, [T - dt, T])
    r1, r0 = rows[T], rows[T - dt]
    f1 = r1.index('1')
    d1 = defects(r1, f1, trust); d0 = defects(r0, r0.index('1'), trust + dt)
    out = []
    for a, b, pl, pr, w in d1:
        best = None
        for name, v in SPEEDS.items():
            pred = a - v * dt
            for a0, b0, _, _, w0 in d0:
                if w0 == w and abs(a0 - pred) <= 3:
                    if best is None or abs(a0 - pred) < best[1]:
                        best = (name, abs(a0 - pred))
        out.append((a - off - len(prefix), b - a, w, best[0] if best else '?'))
    if verbose:
        print('front', f1 - off - len(prefix), 'trust up to', trust - off - len(prefix))
        print(out)
    return out
if __name__ == '__main__':
    T = int(sys.argv[1]); ph = int(sys.argv[2]); pre = sys.argv[3] if len(sys.argv) > 3 else ''
    dt = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    analyse(T, ph, pre, dt)
