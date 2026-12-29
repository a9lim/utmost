"""Collision catalog: an A-line object (left) against one Ebar (right), at
all six relative phases (72 placements; outcome classes come in multiples
of 12, one per phase).  Objects: 'A', 'A4' (r110.GLIDERS words), 'front'
(the left front's state-3 stream object, Cook's A^4 plus a trailing A, cut
from a single 1 on zeros).  Outcomes are the defects left 1610 steps on,
labelled by velocity over 210 steps (A, Ebar, stat, B/Bbar; '?' = other,
e.g. F or B at a non-multiple of its period) and Cook width.  Needs the
left lane's scripts/rule110/left/r110.py beside this directory."""
import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
import r110
from r110 import ES, step, to_str, from_str, defects, GLIDERS

W = 12000
MASK = (1 << W) - 1
X0 = 5000      # object
XE = 5300      # Ebar

def evolve(s, T, W=W):
    mask = (1 << W) - 1
    x = from_str(s)
    for _ in range(T):
        x = step(x, mask)
    return to_str(x, W)

def front_object(T=3000, which=0):
    """One stream object from a single 1 on zeros (front state 3)."""
    WF = 6000
    s = ['0'] * WF
    s[WF - 400] = '1'
    s = evolve(''.join(s), T, WF)
    lo = WF - 400 - T + 400
    ds = [d for d in defects(s, lo, WF - 900) if d[4] == 2]
    a, b, pl, pr, w = ds[which]
    return s[a:b], a, pl, pr

def obj_row(name):
    """A row of ether with the object near X0."""
    if name == 'front':
        P, q, pl, pr = front_object()
        q2 = q + 14 * ((X0 - q) // 14)
        left = ''.join(ES[(x - pl) % 14] for x in range(q2))
        right = ''.join(ES[(x - pr) % 14] for x in range(q2 + len(P), W))
        return left + P + right
    k = X0 // 14
    w = ''.join(GLIDERS[g] for g in name.split('+'))
    row = ES * k + w
    return row + r110.ether(W - len(row), phase=0)

def classify(s, lo, hi):
    return [(d[0], d[1], d[4]) for d in defects(s, lo, hi)]

def run(name, j, dk, T=1400, show=False):
    row = evolve(obj_row(name), j)
    # first ES window at or after 2300 + 14*dk
    p = XE + 14 * dk
    while row[p:p + 14] != ES:
        p += 1
    row = (row[:p] + GLIDERS['Ebar'] + row[p:])[:W]
    s1 = evolve(row, T)
    s2 = evolve(s1, 210)
    d1 = classify(s1, 3300, 7700)
    d2 = classify(s2, 3300, 7700)
    out = []
    used = set()
    for (a, b, w) in d1:
        c = (a + b) / 2
        best = None
        for (a2, b2, w2) in d2:
            if w2 != w or (a2, b2) in used:
                continue
            dx = (a2 + b2) / 2 - c
            for lab, v in (('A', 140), ('Ebar', -56), ('stat', 0), ('B', -105), ('Bbar', -105)):
                if abs(dx - v) <= 3:
                    best = (lab, (a2, b2))
        if best:
            used.add(best[1])
            out.append('%s:%d@%d' % (best[0], w, int(c)))
        else:
            out.append('?:%d@%d' % (w, int(c)))
    return ' '.join(out)

if __name__ == '__main__':
    # usage: python3 -I collide.py front A4 A   (72 placements each, ~1 min)
    names = sys.argv[1:] or ['A4', 'A', 'front']
    for name in names:
        seen = {}
        for j in range(12):
            for dk in range(6):
                sig = run(name, j, dk)
                key = ' '.join(t.split('@')[0] for t in sig.split())
                seen.setdefault(key, []).append((j, dk, sig))
        print('==', name, len(seen), 'outcome classes')
        for key, lst in sorted(seen.items(), key=lambda kv: -len(kv[1])):
            print('  %-28s x%-3d e.g. (j,dk)=%s  %s' % (key, len(lst), lst[0][:2], lst[0][2][:90]))
        sys.stdout.flush()
