"""Clean left caps: zeros | prefix | ether(phase) whose front settles into a
chosen state and leaves nothing else behind that could ever reach a
computation placed in the ether.

For each prefix (all strings up to LMAX, or the empty one) and ether phase,
run T steps; classify the front state (which.identify on the first 160
offsets); classify every defect between the front and the right cut's
light cone by its speed (two snapshots dt apart, matched by width and
predicted position over the known glider speeds).  A null cap (state 0, 2,
5) is clean if every defect moves left; an A-stream cap (state 3, 4) is
clean if every defect moves left or is a stream object (width 2 at speed
2/3, emitted at the front's rate).  Stationary or right-moving junk would
meet a computation (its tape drifts left without bound), so it disqualifies.

python cleancap.py LMAX T [phases]
"""
import sys
from front import setup, evolve
from r110 import defects
from which import identify

SPEEDS = {'A': 2 / 3, 'D': 0.2, 'C': 0.0, 'F': -1 / 9, 'H': -18 / 92,
          'gun': -20 / 77, 'E': -4 / 15, 'G': -1 / 3, 'B': -0.5}
LEFT = {'F', 'H', 'gun', 'E', 'G', 'B'}


def speeds(T, phase, prefix, dt=60):
    s, off, trust = setup(T, 'ether:%d' % phase, prefix)
    rows, W = evolve(s, T, [T - dt, T])
    r1, r0 = rows[T], rows[T - dt]
    f1 = r1.index('1')
    st = identify(r1[f1:f1 + 160])
    d1 = defects(r1, f1, trust)
    d0 = defects(r0, r0.index('1'), trust + dt)
    out = []
    for a, b, pl, pr, w in d1:
        best = None
        for name, v in SPEEDS.items():
            pred = a - v * dt
            for a0, b0, _, _, w0 in d0:
                if w0 == w and abs(a0 - pred) <= 3:
                    if best is None or abs(a0 - pred) < best[1]:
                        best = (name, abs(a0 - pred))
        out.append((a - off - len(prefix), w, best[0] if best else '?'))
    return st, out


def verdict(st, out):
    if st is None:
        return None
    k = st[0]
    junk = []
    for pos, w, name in out:
        if name in LEFT:
            continue
        if k in (3, 4) and name == 'A' and w == 2:
            continue
        junk.append((pos, w, name))
    return junk


if __name__ == '__main__':
    LMAX = int(sys.argv[1]); T = int(sys.argv[2])
    phases = [int(p) for p in sys.argv[3].split(',')] if len(sys.argv) > 3 else range(14)
    found = {}
    for L in range(0, LMAX + 1):
        for v in range(1 << L):
            pre = format(v, '0%db' % L) if L else ''
            if L and pre[0] != '1':
                continue
            for ph in phases:
                st, out = speeds(T, ph, pre)
                j = verdict(st, out)
                if j == [] and st[0] not in found:
                    found[st[0]] = (pre, ph)
                    print('clean cap: state', st[0], 'prefix', repr(pre), 'ether phase', ph,
                          'defects', out[:6], flush=True)
    print('found', found)
